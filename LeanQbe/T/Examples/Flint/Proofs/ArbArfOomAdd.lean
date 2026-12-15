/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.Arf
public import LeanQbe.T.Examples.Flint.Spec.BigNumOom
public import LeanQbe.T.Examples.Flint.Spec.ArfOom
public import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
public import LeanQbe.T.Examples.Flint.Proofs.Mag
public import LeanQbe.T.Examples.Flint.Proofs.ArfMath
public import LeanQbe.T.Examples.Flint.Proofs.ArfCore
public import LeanQbe.T.Examples.Flint.Proofs.ArfConv
public import LeanQbe.T.Examples.Flint.Proofs.ArfOps
public import LeanQbe.T.Examples.Flint.Proofs.ArbAlgMath
public import LeanQbe.T.Examples.Flint.Proofs.ArbArfOomShift
public import LeanQbe.T.Examples.Flint.Proofs.ArbArfOomCore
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
# Unbudgeted OOM `arf` Additive & Multiplicative WP Proofs (`Flint/Proofs/ArbArfOomAdd.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `arf_add_err`, `arf_sub_err`, and `arf_mul_err` under their unbudgeted, aliasing-safe
`ArbCtxPtrs` OOM contracts.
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
open LeanQbe.T.Std.BigNum.Src.BigRat
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.Mag
open LeanQbe.T.Examples.Flint.Src.Arf
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

/-! ## Private `ArfBinPre`, Scratch Carving, & Alignment Helpers -/

private theorem wp_ld {Γ : Env} {t : Ty} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {v : Val t} {k : Val t → Expr Val Cont rs}
    (h : loadVal m t p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load t (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_store2_ret_and {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {ctx v1 v2 : BitVec 64} {a : Arg Val i64}
    (h : storeOk m i64 (ctx + 8#64) ∧
      storeOk (storeMem m i64 (ctx + 8#64) v1) i64 (ctx + 16#64) ∧
      Q (a.val, ()) (storeMem (storeMem m i64 (ctx + 8#64) v1) i64 (ctx + 16#64) v2)) :
    wp Γ Q X (.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 8)) fun p1 =>
      .store (t := i64) (Arg.var v1) (Arg.var p1.1)
        (.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 16)) fun p2 =>
        .store (t := i64) (Arg.var v2) (Arg.var p2.1) (.ret (a, ())))) m := by
  fsteps_straight; exact ⟨h.1, by fsteps_straight; exact ⟨h.2.1, by fsteps_straight; exact h.2.2⟩⟩

private theorem arfBinPre_to_unaryPre_x {st : PoolState} {res x y : BitVec 64} {vx vy : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArfBinPre st res x y vx vy ⋆ R) m) :
    ∃ Extra : Mem 64 → Prop,
      (ArfUnaryPre st res x vx ⋆ Extra ⋆ R) m ∧
      (∀ m' P, (ArfUnaryRest st res x vx ⋆ Extra ⋆ P) m' →
        (ArfBinRest st res x y vx vy ⋆ P) m') := by
  unfold ArfBinPre at hm; unfold ArfUnaryPre ArfUnaryRest ArfBinRest
  by_cases h1 : res = x
  · subst h1; simp only [↓reduceIte] at hm ⊢
    by_cases h2 : res = y
    · subst h2; simp only [↓reduceIte] at hm ⊢
      obtain ⟨m1, m2, hu, hd, ⟨_, hm1⟩, hm2⟩ := sep_iff.mp hm
      have h0 : (ArfAt st res vx ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
      exact ⟨emp, fperm% h0, fun _ _ h => fperm% h⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      exact ⟨ArfAt st y vy, fperm% hm, fun _ _ h => fperm% h⟩
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : res = y
    · subst h2; simp only [↓reduceIte] at hm ⊢
      have hslot := sep_mono (P' := ArfSlot res) (fun _ h => arfAt_to_slot h)
        (fperm% hm : (ArfAt st res vy ⋆ _) m)
      exact ⟨emp, fperm% hslot, fun _ _ h => fperm% h⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : x = y
      · subst h3; simp only [↓reduceIte] at hm ⊢
        obtain ⟨m1, m2, hu, hd, ⟨_, hm1⟩, hm2⟩ := sep_iff.mp hm
        have h0 : ((ArfSlot res ⋆ ArfAt st x vx) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
        exact ⟨emp, fperm% h0, fun _ _ h => fperm% h⟩
      · simp only [h3, ↓reduceIte] at hm ⊢
        exact ⟨ArfAt st y vy, fperm% hm, fun _ _ h => fperm% h⟩

private theorem arfBinPre_to_unaryPre_y {st : PoolState} {res x y : BitVec 64} {vx vy : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArfBinPre st res x y vx vy ⋆ R) m) :
    ∃ Extra : Mem 64 → Prop,
      (ArfUnaryPre st res y vy ⋆ Extra ⋆ R) m ∧
      (∀ m' P, (ArfUnaryRest st res y vy ⋆ Extra ⋆ P) m' →
        (ArfBinRest st res x y vx vy ⋆ P) m') := by
  unfold ArfBinPre at hm; unfold ArfUnaryPre ArfUnaryRest ArfBinRest
  by_cases h1 : res = x
  · subst h1; simp only [↓reduceIte] at hm ⊢
    by_cases h2 : res = y
    · subst h2; simp only [↓reduceIte] at hm ⊢
      obtain ⟨m1, m2, hu, hd, ⟨rfl, hm1⟩, hm2⟩ := sep_iff.mp hm
      have h0 : (ArfAt st res vx ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
      exact ⟨emp, fperm% h0, fun _ _ h => fperm% h⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      have hslot := sep_mono (P' := ArfSlot res) (fun _ h => arfAt_to_slot h)
        (fperm% hm : (ArfAt st res vx ⋆ _) m)
      exact ⟨emp, fperm% hslot, fun _ _ h => fperm% h⟩
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : res = y
    · subst h2; simp only [↓reduceIte] at hm ⊢
      exact ⟨ArfAt st x vx, fperm% hm, fun _ _ h => fperm% h⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : x = y
      · subst h3; simp only [↓reduceIte] at hm ⊢
        obtain ⟨m1, m2, hu, hd, ⟨rfl, hm1⟩, hm2⟩ := sep_iff.mp hm
        have h0 : ((ArfSlot res ⋆ ArfAt st x vx) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
        exact ⟨emp, fperm% h0, fun _ _ h => fperm% h⟩
      · simp only [h3, ↓reduceIte] at hm ⊢
        exact ⟨ArfAt st x vx, fperm% hm, fun _ _ h => fperm% h⟩

private theorem arfBinPre_mono {st st' : PoolState} {res x y : BitVec 64} {vx vy : ArfVal}
    {m : Mem 64} (hExt : st.Extends st') (hm : ArfBinPre st res x y vx vy m) :
    ArfBinPre st' res x y vx vy m := by
  unfold ArfBinPre at hm ⊢
  by_cases h1 : res = x
  · subst h1; simp only [↓reduceIte] at hm ⊢
    by_cases h2 : res = y
    · subst h2; simp only [↓reduceIte] at hm ⊢; exact ⟨hm.1, ArfAt.mono hExt hm.2⟩
    · simp only [h2, ↓reduceIte] at hm ⊢
      have h' := sep_mono (P' := ArfAt st' res vx) (fun _ h => ArfAt.mono hExt h) hm
      rw [sep_comm] at h' ⊢; exact sep_mono (P' := ArfAt st' y vy) (fun _ h => ArfAt.mono hExt h) h'
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : res = y
    · subst h2; simp only [↓reduceIte] at hm ⊢
      have h' := sep_mono (P' := ArfAt st' res vy) (fun _ h => ArfAt.mono hExt h) hm
      rw [sep_comm] at h' ⊢; exact sep_mono (P' := ArfAt st' x vx) (fun _ h => ArfAt.mono hExt h) h'
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : x = y
      · subst h3; simp only [↓reduceIte] at hm ⊢
        refine ⟨hm.1, ?_⟩
        have h' := hm.2; rw [sep_comm] at h' ⊢
        exact sep_mono (P' := ArfAt st' x vx) (fun _ h => ArfAt.mono hExt h) h'
      · simp only [h3, ↓reduceIte] at hm ⊢
        have h' : (ArfAt st x vx ⋆ (ArfAt st y vy ⋆ ArfSlot res)) m := fperm% hm
        have h1' := sep_mono (P' := ArfAt st' x vx) (fun _ h => ArfAt.mono hExt h) h'
        have h2' : (ArfAt st y vy ⋆ (ArfAt st' x vx ⋆ ArfSlot res)) m := fperm% h1'
        have h3' := sep_mono (P' := ArfAt st' y vy) (fun _ h => ArfAt.mono hExt h) h2'
        fperm h3'

private theorem oom_region_split_112 (s : BitVec 64) :
    region s 112 =
      (region s 24 ⋆ region (s + 24#64) 24 ⋆ region (s + 48#64) 16 ⋆
        region (s + 64#64) 16 ⋆ region (s + 80#64) 16 ⋆ region (s + 96#64) 16) := by
  have h1 := region_split (a := s) (n1 := 24) (n2 := 88) (by decide)
  have h2 := region_split (a := s + 24#64) (n1 := 24) (n2 := 64) (by decide)
  have h3 := region_split (a := s + 48#64) (n1 := 16) (n2 := 48) (by decide)
  have h4 := region_split (a := s + 64#64) (n1 := 16) (n2 := 32) (by decide)
  have h5 := region_split (a := s + 80#64) (n1 := 16) (n2 := 16) (by decide)
  change region s (24 + 88) = _; rw [h1]
  change region s 24 ⋆ region (s + 24#64) (24 + 64) = _; rw [h2]; simp only [BitVec.add_assoc]
  change region s 24 ⋆ (region (s + 24#64) 24 ⋆ region (s + 48#64) (16 + 48)) = _
  rw [h3]; simp only [BitVec.add_assoc]
  change region s 24 ⋆ (region (s + 24#64) 24 ⋆
    (region (s + 48#64) 16 ⋆ region (s + 64#64) (16 + 32))) = _
  rw [h4]; simp only [BitVec.add_assoc]
  change region s 24 ⋆ (region (s + 24#64) 24 ⋆
    (region (s + 48#64) 16 ⋆ (region (s + 64#64) 16 ⋆ region (s + 80#64) (16 + 16)))) = _
  rw [h5]; simp only [BitVec.add_assoc]; ac_rfl

private theorem oom_add_carve6 {s : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region s 112 ⋆ P) m) :
    (ArfSlot s ⋆ ArfSlot (s + 24#64) ⋆ MagSlot (s + 48#64) ⋆
      MagSlot (s + 64#64) ⋆ MagSlot (s + 80#64) ⋆ MagSlot (s + 96#64) ⋆ P) m := by
  rw [oom_region_split_112 s] at hm
  fsep_apply! [region24_to_arfSlot, region16_to_magSlot] at hm; fperm hm

private theorem oom_add_collapse6 {s : BitVec 64} {cap : Nat} {P : Mem 64 → Prop} {m : Mem 64}
    (h112 : 112 ≤ cap) (hcap : cap < 2 ^ 58)
    (hm : (ArfSlot s ⋆ ArfSlot (s + 24#64) ⋆ MagSlot (s + 48#64) ⋆
      MagSlot (s + 64#64) ⋆ MagSlot (s + 80#64) ⋆ MagSlot (s + 96#64) ⋆
      region (s + 112#64) (cap - 112) ⋆ P) m) :
    (region s cap ⋆ P) m := by
  fsep_apply! [arfSlot_to_region24_sep, magSlot_to_region16_sep] at hm
  have h7 : ((region s 24 ⋆ region (s + 24#64) 24 ⋆ region (s + 48#64) 16 ⋆
      region (s + 64#64) 16 ⋆ region (s + 80#64) 16 ⋆ region (s + 96#64) 16) ⋆
      (region (s + 112#64) (cap - 112) ⋆ P)) m := fperm% hm
  rw [← oom_region_split_112 s] at h7
  have h8 := region_merge_step (a := 112) (b := cap - 112) (by omega)
    (fperm% h7 : (region s 112 ⋆ region (s + 112#64) (cap - 112) ⋆ P) m)
  rwa [show 112 + (cap - 112) = cap by omega] at h8

private theorem oom_add_pair_loads {s px py x1m x1e x1sp y1m y1e y1sp am ae bm be : BitVec 64}
    {P : Mem 64 → Prop} {m : Mem 64}
    (hpair : (px = s ∧ py = s + 24#64 ∧ am = x1m ∧ ae = x1e ∧ bm = y1m ∧ be = y1e) ∨
      (px = s + 24#64 ∧ py = s ∧ am = y1m ∧ ae = y1e ∧ bm = x1m ∧ be = x1e))
    (hm : (cell64 s x1m ⋆ cell64 (s + 8#64) x1e ⋆ cell64 (s + 16#64) x1sp ⋆
      cell64 (s + 24#64) y1m ⋆ cell64 (s + 24#64 + 8#64) y1e ⋆
      cell64 (s + 24#64 + 16#64) y1sp ⋆ P) m) :
    loadVal m i64 px = some am ∧ loadVal m i64 (px + 8#64) = some ae ∧
    loadVal m i64 py = some bm ∧ loadVal m i64 (py + 8#64) = some be := by
  rcases hpair with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨loadVal_cell64 (fperm% hm), loadVal_cell64 (fperm% hm),
      loadVal_cell64 (fperm% hm), loadVal_cell64 (fperm% hm)⟩
  · exact ⟨loadVal_cell64 (fperm% hm), loadVal_cell64 (fperm% hm),
      loadVal_cell64 (fperm% hm), loadVal_cell64 (fperm% hm)⟩

private theorem oom_add_drop_cells6 {s x1m x1e x1sp y1m y1e y1sp : BitVec 64} {cap : Nat}
    {vex vey : Option Rat} {P : Mem 64 → Prop} {m : Mem 64} (h112 : 112 ≤ cap) (hcap : cap < 2 ^ 58)
    (hm : (cell64 s x1m ⋆ cell64 (s + 8#64) x1e ⋆ cell64 (s + 16#64) x1sp ⋆
      cell64 (s + 24#64) y1m ⋆ cell64 (s + 24#64 + 8#64) y1e ⋆
      cell64 (s + 24#64 + 16#64) y1sp ⋆ MagAt (s + 48#64) vex ⋆ MagAt (s + 64#64) vey ⋆
      MagSlot (s + 80#64) ⋆ MagSlot (s + 96#64) ⋆ region (s + 112#64) (cap - 112) ⋆ P) m) :
    (region s cap ⋆ P) m := by
  have h1 : (ArfSlot s ⋆ (cell64 (s + 24#64) y1m ⋆ cell64 (s + 24#64 + 8#64) y1e ⋆
      cell64 (s + 24#64 + 16#64) y1sp ⋆ MagAt (s + 48#64) vex ⋆ MagAt (s + 64#64) vey ⋆
      MagSlot (s + 80#64) ⋆ MagSlot (s + 96#64) ⋆ region (s + 112#64) (cap - 112) ⋆ P)) m := by
    obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp (fperm% hm :
      ((cell64 s x1m ⋆ cell64 (s + 8#64) x1e ⋆ cell64 (s + 16#64) x1sp) ⋆
        (cell64 (s + 24#64) y1m ⋆ cell64 (s + 24#64 + 8#64) y1e ⋆
          cell64 (s + 24#64 + 16#64) y1sp ⋆ MagAt (s + 48#64) vex ⋆ MagAt (s + 64#64) vey ⋆
          MagSlot (s + 80#64) ⋆ MagSlot (s + 96#64) ⋆ region (s + 112#64) (cap - 112) ⋆ P)) m)
    exact sep_iff.mpr ⟨ma, mb, hu, hd, ⟨x1m, x1e, x1sp, hma⟩, hmb⟩
  have h2 : (ArfSlot (s + 24#64) ⋆ (ArfSlot s ⋆ MagAt (s + 48#64) vex ⋆ MagAt (s + 64#64) vey ⋆
      MagSlot (s + 80#64) ⋆ MagSlot (s + 96#64) ⋆ region (s + 112#64) (cap - 112) ⋆ P)) m := by
    obtain ⟨ma, mb, hu, hd, hma, hmb⟩ := sep_iff.mp (fperm% h1 :
      ((cell64 (s + 24#64) y1m ⋆ cell64 (s + 24#64 + 8#64) y1e ⋆
        cell64 (s + 24#64 + 16#64) y1sp) ⋆
        (ArfSlot s ⋆ MagAt (s + 48#64) vex ⋆ MagAt (s + 64#64) vey ⋆
          MagSlot (s + 80#64) ⋆ MagSlot (s + 96#64) ⋆ region (s + 112#64) (cap - 112) ⋆ P)) m)
    exact sep_iff.mpr ⟨ma, mb, hu, hd, ⟨y1m, y1e, y1sp, hma⟩, hmb⟩
  fsep_apply! [magAt_to_slot] at h2
  exact oom_add_collapse6 h112 hcap (fperm% h2)

private theorem oom_add_pair_reads {st2 st3 : PoolState} {s px py x1m x1e x1sp y1m y1e y1sp
    am ae bm be : BitVec 64} {zx1 zy1 zb : Int} {P : Mem 64 → Prop} {m : Mem 64}
    (hExt : st2.Extends st3) (hdb : BigInt.Denotes st2 bm zb)
    (hdx1 : BigInt.Denotes st2 x1m zx1) (hdy1 : BigInt.Denotes st2 y1m zy1)
    (hwfX1 : ArfWord.Wf st2 x1m x1e x1sp (.finite (dyadicVal zx1 x1e.toInt)))
    (hwfY1 : ArfWord.Wf st2 y1m y1e y1sp (.finite (dyadicVal zy1 y1e.toInt)))
    (hpair : (px = s ∧ py = s + 24#64 ∧ am = x1m ∧ ae = x1e ∧ bm = y1m ∧ be = y1e) ∨
      (px = s + 24#64 ∧ py = s ∧ am = y1m ∧ ae = y1e ∧ bm = x1m ∧ be = x1e))
    (hm : (cell64 s x1m ⋆ cell64 (s + 8#64) x1e ⋆ cell64 (s + 16#64) x1sp ⋆
      cell64 (s + 24#64) y1m ⋆ cell64 (s + 24#64 + 8#64) y1e ⋆
      cell64 (s + 24#64 + 16#64) y1sp ⋆ P) m) :
    ArfReads st3 m py (.finite (dyadicVal zb be.toInt)) := by
  rcases hpair with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [BigInt.Denotes.eq_unique hdb hdy1]
    exact ⟨bm, be, y1sp, ArfWord.Wf.mono hExt hwfY1,
      loadVal_cell64 (fperm% hm), loadVal_cell64 (fperm% hm),
      loadVal_cell64 (fperm% hm)⟩
  · rw [BigInt.Denotes.eq_unique hdb hdx1]
    exact ⟨bm, be, x1sp, ArfWord.Wf.mono hExt hwfX1,
      loadVal_cell64 (fperm% hm), loadVal_cell64 (fperm% hm),
      loadVal_cell64 (fperm% hm)⟩

private theorem allocTrack_ok6 {ok1 ok2 ok3 ok4 ok5 ok6 : Bool} {p1 p2 p3 p4 p5 p6 : BitVec 64}
    (h1F : ok1 = false → true = false ∨ p1 = 0#64) (h2F : ok2 = false → ok1 = false ∨ p2 = 0#64)
    (h3F : ok3 = false → ok2 = false ∨ p3 = 0#64) (h4F : ok4 = false → ok3 = false ∨ p4 = 0#64)
    (h5F : ok5 = false → ok4 = false ∨ p5 = 0#64) (h6F : ok6 = false → ok5 = false ∨ p6 = 0#64)
    (hp1 : p1 ≠ 0#64) (hp2 : p2 ≠ 0#64) (hp3 : p3 ≠ 0#64)
    (hp4 : p4 ≠ 0#64) (hp5 : p5 ≠ 0#64) (hp6 : p6 ≠ 0#64) : ok6 = true := by
  cases ok1 <;> cases ok2 <;> cases ok3 <;> cases ok4 <;> cases ok5 <;> cases ok6 <;>
    simp_all

public theorem allocTrack_ok3 {ok1 ok2 ok3 : Bool} {p1 p2 p3 : BitVec 64}
    (h1F : ok1 = false → true = false ∨ p1 = 0#64) (h2F : ok2 = false → ok1 = false ∨ p2 = 0#64)
    (h3F : ok3 = false → ok2 = false ∨ p3 = 0#64)
    (hp1 : p1 ≠ 0#64) (hp2 : p2 ≠ 0#64) (hp3 : p3 ≠ 0#64) : ok3 = true := by
  cases ok1 <;> cases ok2 <;> cases ok3 <;> simp_all

public theorem oom_cell64_disjoint {p v1 v2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v1 ⋆ cell64 p v2 ⋆ R) m) : False := by
  have hm' : ((cell64 p v1 ⋆ cell64 p v2) ⋆ R) m := fperm% h
  obtain ⟨m12, _, _, _, h12, _⟩ := sep_iff.mp hm'
  obtain ⟨m1, m2, _, hd12, h1, h2⟩ := sep_iff.mp h12
  have hp1 : p ∈ m1 := by
    rw [← h1, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have hp2 : p ∈ m2 := by
    rw [← h2, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  exact eq_empty_iff_forall_not_mem.mp hd12 p (by rw [inter_eq, mem_inter_iff]; exact ⟨hp1, hp2⟩)

public theorem arfBinRest_mono_sep {st st' : PoolState} {res x y : BitVec 64} {vx vy : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (ArfBinRest st res x y vx vy ⋆ R) m) : (ArfBinRest st' res x y vx vy ⋆ R) m :=
  sep_mono (P' := ArfBinRest st' res x y vx vy) (fun _ h => ArfBinRest.mono hExt h) hm

public theorem arfUnaryRest_mono_sep {st st' : PoolState} {res x : BitVec 64} {vx : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (ArfUnaryRest st res x vx ⋆ R) m) : (ArfUnaryRest st' res x vx ⋆ R) m :=
  sep_mono (P' := ArfUnaryRest st' res x vx) (fun _ h => ArfUnaryRest.mono hExt h) hm

public theorem arfBinPre_mono_sep {st st' : PoolState} {res x y : BitVec 64} {vx vy : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (ArfBinPre st res x y vx vy ⋆ R) m) : (ArfBinPre st' res x y vx vy ⋆ R) m :=
  sep_mono (P' := ArfBinPre st' res x y vx vy) (fun _ h => arfBinPre_mono hExt h) hm

public theorem oom_magAt_to_slot_sep {p : BitVec 64} {v : Option Rat} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (MagAt p v ⋆ R) m) : (MagSlot p ⋆ R) m :=
  sep_mono (P' := MagSlot p) (fun _ h => magAt_to_slot h) hm


private theorem arf_add_large_gap_oom_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctx poolPtr scrPtr res err py am ae bm be prec' : BitVec 64}
    {x1m x1e x1sp y1m y1e y1sp : BitVec 64} {scrCap : Nat}
    {st2 : PoolState} {zx1 zy1 za zb : Int} {vex vey : Option Rat}
    {H : Mem 64 → Prop} {m8 : Mem 64}
    (hRoundOom : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrOomSpec)
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (h112Le : 112 ≤ scrCap) (hcap58 : scrCap < 2 ^ 58)
    (hwf2 : st2.Wf)
    (hda : BigInt.Denotes st2 am za) (hdb : BigInt.Denotes st2 bm zb)
    (hdx1 : BigInt.Denotes st2 x1m zx1) (hdy1 : BigInt.Denotes st2 y1m zy1)
    (hwfX1F : ArfWord.Wf st2 x1m x1e x1sp (.finite (dyadicVal zx1 x1e.toInt)))
    (hwfY1F : ArfWord.Wf st2 y1m y1e y1sp (.finite (dyadicVal zy1 y1e.toInt)))
    (hpair : (py = scrPtr + 24#64 ∧ am = x1m ∧ ae = x1e ∧ bm = y1m ∧ be = y1e) ∨
      (py = scrPtr ∧ am = y1m ∧ ae = y1e ∧ bm = x1m ∧ be = x1e))
    (hm8 : (BiPool.At poolPtr st2 ⋆
      cell64 scrPtr x1m ⋆ cell64 (scrPtr + 8#64) x1e ⋆ cell64 (scrPtr + 16#64) x1sp ⋆
      cell64 (scrPtr + 24#64) y1m ⋆ cell64 (scrPtr + 24#64 + 8#64) y1e ⋆
      cell64 (scrPtr + 24#64 + 16#64) y1sp ⋆
      MagAt (scrPtr + 48#64) vex ⋆ MagAt (scrPtr + 64#64) vey ⋆
      MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆
      ArfSlot res ⋆ MagSlot err ⋆ region (scrPtr + 112#64) (scrCap - 112) ⋆ H) m8)
    (hFail : ∀ st3 m9, st3.Wf → st2.Extends st3 →
      (region scrPtr scrCap ⋆ BiPool.At poolPtr st3 ⋆ ArfSlot res ⋆ MagSlot err ⋆ H) m9 →
      storeOk m9 i64 (ctx + 8#64) ∧
      storeOk (storeMem m9 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
      Q (0#64, ()) (storeMem (storeMem m9 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)))
    (hOk : ∀ st3 vr ve3 m13, st3.Wf → st2.Extends st3 →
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
  refine wp_call_spec hRoundOom ?_; dsimp only [vals, Arg.val]
  refine ⟨st2, za, _, hwf2, hda, fperm% hm8,
    fun rc3 st3 vr vez m9 _ hwf3 hExt3 => ?_⟩
  constructor
  · intro h1 hcovZ hm9; subst h1; dsimp only; fguard
    have hrPy3 : ArfReads st3 m9 py (.finite (dyadicVal zb be.toInt)) := by
      rcases hpair with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · rw [BigInt.Denotes.eq_unique hdb hdy1]
        exact ⟨bm, be, y1sp, ArfWord.Wf.mono hExt3 hwfY1F,
          loadVal_cell64 (fperm% hm9), loadVal_cell64 (fperm% hm9),
          loadVal_cell64 (fperm% hm9)⟩
      · rw [BigInt.Denotes.eq_unique hdb hdx1]
        exact ⟨bm, be, x1sp, ArfWord.Wf.mono hExt3 hwfX1F,
          loadVal_cell64 (fperm% hm9), loadVal_cell64 (fperm% hm9),
          loadVal_cell64 (fperm% hm9)⟩
    refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
    refine ⟨st3, .finite (dyadicVal zb be.toInt), _, hwf3, hrPy3, fperm% hm9,
      fun vym m10 hleYm _ hm10 => ?_⟩
    dsimp only
    refine wp_mag_add_at hMagAdd (fperm% hm10 :
        (MagSlot err ⋆ MagAt (scrPtr + 48#64) vex ⋆ MagAt (scrPtr + 64#64) vey ⋆ _) m10)
      fun ve1 m11 hleE1 hm11 => ?_
    refine wp_mag_add_inplace hMagAdd (fperm% hm11 :
        (MagAt err ve1 ⋆ MagAt (scrPtr + 80#64) vez ⋆ _) m11)
      fun ve2 m12 hleE2 hm12 => ?_
    refine wp_mag_add_inplace hMagAdd (fperm% hm12 :
        (MagAt err ve2 ⋆ MagAt (scrPtr + 96#64) vym ⋆ _) m12)
      fun ve3 m13 hleE3 hm13 => ?_
    have h13b := hm13
    fsep_apply [oom_magAt_to_slot_sep (p := scrPtr + 80#64),
      oom_magAt_to_slot_sep (p := scrPtr + 96#64)] at h13b
    have h13c := oom_add_drop_cells6 h112Le hcap58 (fperm% h13b :
      (cell64 scrPtr x1m ⋆ cell64 (scrPtr + 8#64) x1e ⋆ cell64 (scrPtr + 16#64) x1sp ⋆
        cell64 (scrPtr + 24#64) y1m ⋆ cell64 (scrPtr + 24#64 + 8#64) y1e ⋆
        cell64 (scrPtr + 24#64 + 16#64) y1sp ⋆ MagAt (scrPtr + 48#64) vex ⋆
        MagAt (scrPtr + 64#64) vey ⋆ MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆
        region (scrPtr + 112#64) (scrCap - 112) ⋆ _) m13)
    exact wp_store2_ret_and (hOk st3 vr ve3 m13 hwf3 hExt3
      ⟨vez, vym, ve1, ve2, hcovZ, hleYm, hleE1, hleE2, hleE3⟩ (fperm% h13c))
  · intro h0 hm9; subst h0; dsimp only; fguard
    have h9c := oom_add_drop_cells6 h112Le hcap58 (fperm% hm9 :
      (cell64 scrPtr x1m ⋆ cell64 (scrPtr + 8#64) x1e ⋆ cell64 (scrPtr + 16#64) x1sp ⋆
        cell64 (scrPtr + 24#64) y1m ⋆ cell64 (scrPtr + 24#64 + 8#64) y1e ⋆
        cell64 (scrPtr + 24#64 + 16#64) y1sp ⋆ MagAt (scrPtr + 48#64) vex ⋆
        MagAt (scrPtr + 64#64) vey ⋆ MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆
        region (scrPtr + 112#64) (scrCap - 112) ⋆ _) m9)
    exact wp_store2_ret_and (hFail st3 m9 hwf3 hExt3 (fperm% h9c))

private theorem arf_add_small_tail_oom_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctx poolPtr scrPtr res err sm se prec' : BitVec 64}
    {x1m x1e x1sp y1m y1e y1sp : BitVec 64} {scrCap : Nat}
    {st3 : PoolState} {zsm : Int} {vex vey : Option Rat}
    {H : Mem 64 → Prop} {m9 : Mem 64}
    (hRoundOom : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrOomSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (h112Le : 112 ≤ scrCap) (hcap58 : scrCap < 2 ^ 58)
    (hwf3 : st3.Wf) (hdenSm : BigInt.Denotes st3 sm zsm)
    (hm9 : (BiPool.At poolPtr st3 ⋆
      cell64 scrPtr x1m ⋆ cell64 (scrPtr + 8#64) x1e ⋆ cell64 (scrPtr + 16#64) x1sp ⋆
      cell64 (scrPtr + 24#64) y1m ⋆ cell64 (scrPtr + 24#64 + 8#64) y1e ⋆
      cell64 (scrPtr + 24#64 + 16#64) y1sp ⋆
      MagAt (scrPtr + 48#64) vex ⋆ MagAt (scrPtr + 64#64) vey ⋆
      MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆
      ArfSlot res ⋆ MagSlot err ⋆ region (scrPtr + 112#64) (scrCap - 112) ⋆ H) m9)
    (hOk : ∀ st4 vr ve2 m12, st4.Wf → st3.Extends st4 →
      (∃ vez ve1, ArfRatErrCovers (dyadicVal zsm se.toInt) vr vez ∧
        magLe (magAddOpt vex vey) ve1 ∧ magLe (magAddOpt ve1 vez) ve2) →
      (region scrPtr scrCap ⋆ BiPool.At poolPtr st4 ⋆ ArfAt st4 res vr ⋆ MagAt err ve2 ⋆ H) m12 →
      storeOk m12 i64 (ctx + 8#64) ∧
      storeOk (storeMem m12 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
      Q (1#64, ()) (storeMem (storeMem m12 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)))
    (hFail : ∀ st4 m10, st4.Wf → st3.Extends st4 →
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
  refine wp_call_spec hRoundOom ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, zsm, _, hwf3, hdenSm, fperm% hm9,
    fun ok st4 vr vez m10 _ hwf4 hExt4 => ?_⟩
  constructor
  · intro h1 hcovZ hm10; subst h1; dsimp only
    refine wp_join0 (fun m12 => ∃ ve2 ve1,
        magLe (magAddOpt vex vey) ve1 ∧ magLe (magAddOpt ve1 vez) ve2 ∧
        (region scrPtr scrCap ⋆ BiPool.At poolPtr st4 ⋆ ArfAt st4 res vr ⋆
          MagAt err ve2 ⋆ H) m12) ?_ ?_
    · intro _ m12 ⟨ve2, ve1, hle1, hle2, hm12⟩; dsimp only [Blocks.get_here]
      exact wp_store2_ret_and (hOk st4 vr ve2 m12 hwf4 hExt4 ⟨vez, ve1, hcovZ, hle1, hle2⟩ hm12)
    intro Jret hJret; fguard
    refine wp_mag_add_at hMagAdd (fperm% hm10 :
        (MagSlot err ⋆ MagAt (scrPtr + 48#64) vex ⋆ MagAt (scrPtr + 64#64) vey ⋆ _) m10)
      fun ve1 m11 hleE1 hm11 => ?_
    refine wp_mag_add_inplace hMagAdd (fperm% hm11 :
        (MagAt err ve1 ⋆ MagAt (scrPtr + 80#64) vez ⋆ _) m11)
      fun ve2 m12 hleE2 hm12 => ?_
    have h4 := oom_magAt_to_slot_sep (fperm% hm12 : (MagAt (scrPtr + 80#64) vez ⋆
      _) m12)
    have h5 := oom_add_drop_cells6 h112Le hcap58 (fperm% h4 :
      (cell64 scrPtr x1m ⋆ cell64 (scrPtr + 8#64) x1e ⋆ cell64 (scrPtr + 16#64) x1sp ⋆
        cell64 (scrPtr + 24#64) y1m ⋆ cell64 (scrPtr + 24#64 + 8#64) y1e ⋆
        cell64 (scrPtr + 24#64 + 16#64) y1sp ⋆ MagAt (scrPtr + 48#64) vex ⋆
        MagAt (scrPtr + 64#64) vey ⋆ MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆
        region (scrPtr + 112#64) (scrCap - 112) ⋆ _) m12)
    fsteps_straight; exact hJret m12 ⟨ve2, ve1, hleE1, hleE2, fperm% h5⟩
  · intro h0 hm10; subst h0; dsimp only
    refine wp_join0 (fun m10' =>
        (region scrPtr scrCap ⋆ BiPool.At poolPtr st4 ⋆ ArfSlot res ⋆ MagSlot err ⋆ H) m10') ?_ ?_
    · intro _ m10' hm10'; dsimp only [Blocks.get_here]
      exact wp_store2_ret_and (hFail st4 m10' hwf4 hExt4 hm10')
    intro Jret hJret; fguard
    have h4 := oom_add_drop_cells6 h112Le hcap58 (fperm% hm10 :
      (cell64 scrPtr x1m ⋆ cell64 (scrPtr + 8#64) x1e ⋆ cell64 (scrPtr + 16#64) x1sp ⋆
        cell64 (scrPtr + 24#64) y1m ⋆ cell64 (scrPtr + 24#64 + 8#64) y1e ⋆
        cell64 (scrPtr + 24#64 + 16#64) y1sp ⋆ MagAt (scrPtr + 48#64) vex ⋆
        MagAt (scrPtr + 64#64) vey ⋆ MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆
        region (scrPtr + 112#64) (scrCap - 112) ⋆ _) m10)
    fsteps_straight; exact hJret m10 (fperm% h4)

private theorem arf_add_round_single_oom_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctx poolPtr scrPtr res err x y mS eS prec : BitVec 64} {scrCap : Nat}
    {st : PoolState} {qx qy : Rat} {zS : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (hRoundOom : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrOomSpec)
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hwf : st.Wf) (hdS : BigInt.Denotes st mS zS)
    (hsumS : dyadicVal zS eS.toInt = qx + qy)
    (hmSlot0 : (ArfSlot res ⋆ ArfBinRest st res x y (.finite qx) (.finite qy) ⋆
      (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ MagSlot err ⋆ R)) m)
    (hQ : ∀ rc st' vr er m', (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (∀ qx' qy', ArfVal.finite qx = .finite qx' → ArfVal.finite qy = .finite qy' →
          True → ArfRatErrCovers (qx' + qy') vr er) →
        (ArbCtxPtrs ctx poolPtr st' scrPtr scrCap ⋆ ArfAt st' res vr ⋆ MagAt err er ⋆
          ArfBinRest st' res x y (.finite qx) (.finite qy) ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (ArbCtxPtrs ctx poolPtr st' scrPtr scrCap ⋆ ArfSlot res ⋆ MagSlot err ⋆
          ArfBinRest st' res x y (.finite qx) (.finite qy) ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "arf_set_round_fmpz_err"
      (Arg.var poolPtr, Arg.var res, Arg.var err, Arg.var mS, Arg.var eS, Arg.var prec, ())
      fun r => .ret (Arg.var r.1, ())) m := by
  obtain ⟨_, _, _, hmSU⟩ := arbCtxPtrs_unpack
    (fperm% hmSlot0 : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  refine wp_call_spec hRoundOom ?_; dsimp only [vals, Arg.val]
  refine ⟨st, zS, cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
      ArfBinRest st res x y (.finite qx) (.finite qy) ⋆ R,
    hwf, hdS, fperm% hmSU, fun rc st1 vr er m1 _ hwf1 hExt1 => ?_⟩
  constructor
  · intro h1 hcov hm1; subst h1; dsimp only; fsteps_straight
    have hc := arbCtxPtrs_pack hcap58 hscrPos hscrFit (fperm% hm1 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st1 ⋆
        region scrPtr scrCap ⋆ (ArfAt st1 res vr ⋆ MagAt err er ⋆
          ArfBinRest st res x y (.finite qx) (.finite qy) ⋆ R)) m1)
    have hr := arfBinRest_mono_sep hExt1 (fperm% hc : (ArfBinRest st res x y _ _ ⋆ _) m1)
    refine (hQ 1#64 st1 vr er m1 (Or.inr rfl) hwf1 hExt1).1 rfl (fun qx' qy' hqx hqy _ => ?_)
      (fperm% hr)
    have hqx' := ArfVal.finite.inj hqx; have hqy' := ArfVal.finite.inj hqy
    subst hqx'; subst hqy'; rwa [← hsumS]
  · intro h0 hm1; subst h0; dsimp only; fsteps_straight
    have hc := arbCtxPtrs_pack hcap58 hscrPos hscrFit (fperm% hm1 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st1 ⋆
        region scrPtr scrCap ⋆ (ArfSlot res ⋆ MagSlot err ⋆
          ArfBinRest st res x y (.finite qx) (.finite qy) ⋆ R)) m1)
    have hr := arfBinRest_mono_sep hExt1 (fperm% hc : (ArfBinRest st res x y _ _ ⋆ _) m1)
    exact (hQ 0#64 st1 vr er m1 (Or.inl rfl) hwf1 hExt1).2 rfl (fperm% hr)

private theorem oom_add_restore_fail {Q : Post [i64]}
    {ctx poolPtr scrPtr res err x y sCur cCur : BitVec 64} {scrCap : Nat}
    {st stF : PoolState} {vx vy : ArfVal} {R : Mem 64 → Prop} {mF : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hwfF : stF.Wf) (hExtF : st.Extends stF)
    (hmF : (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At poolPtr stF ⋆ region scrPtr scrCap ⋆ ArfSlot res ⋆ MagSlot err ⋆
      ArfBinRest stF res x y vx vy ⋆ R) mF)
    (hQ0 : (ArbCtxPtrs ctx poolPtr stF scrPtr scrCap ⋆ ArfSlot res ⋆ MagSlot err ⋆
      ArfBinRest stF res x y vx vy ⋆ R)
      (storeMem (storeMem mF i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) →
      Q (0#64, ()) (storeMem (storeMem mF i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap))) :
    storeOk mF i64 (ctx + 8#64) ∧
    storeOk (storeMem mF i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    Q (0#64, ()) (storeMem (storeMem mF i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
      (BitVec.ofNat 64 scrCap)) := by
  have _ : stF.Wf := hwfF; have _ : st.Extends stF := hExtF
  obtain ⟨hok1, hok2, hctx⟩ := arbCtxPtrs_restore_hdr hcap58 hscrPos hscrFit (fperm% hmF :
    (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At poolPtr stF ⋆ region scrPtr scrCap ⋆
      (ArfSlot res ⋆ MagSlot err ⋆ ArfBinRest stF res x y vx vy ⋆ R)) mF)
  exact ⟨hok1, hok2, hQ0 (fperm% hctx)⟩

private theorem oom_add_restore_ok {Q : Post [i64]}
    {ctx poolPtr scrPtr res err x y sCur cCur : BitVec 64} {scrCap : Nat}
    {stF : PoolState} {vx vy vr : ArfVal} {ve : Option Rat} {R : Mem 64 → Prop} {mF : Mem 64}
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hmF : (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At poolPtr stF ⋆ region scrPtr scrCap ⋆ ArfAt stF res vr ⋆ MagAt err ve ⋆
      ArfBinRest stF res x y vx vy ⋆ R) mF)
    (hQ1 : (ArbCtxPtrs ctx poolPtr stF scrPtr scrCap ⋆ ArfAt stF res vr ⋆ MagAt err ve ⋆
      ArfBinRest stF res x y vx vy ⋆ R)
      (storeMem (storeMem mF i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) →
      Q (1#64, ()) (storeMem (storeMem mF i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap))) :
    storeOk mF i64 (ctx + 8#64) ∧
    storeOk (storeMem mF i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    Q (1#64, ()) (storeMem (storeMem mF i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
      (BitVec.ofNat 64 scrCap)) := by
  obtain ⟨hok1, hok2, hctx⟩ := arbCtxPtrs_restore_hdr hcap58 hscrPos hscrFit (fperm% hmF :
    (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
      BiPool.At poolPtr stF ⋆ region scrPtr scrCap ⋆
      (ArfAt stF res vr ⋆ MagAt err ve ⋆ ArfBinRest stF res x y vx vy ⋆ R)) mF)
  exact ⟨hok1, hok2, hQ1 (fperm% hctx)⟩

private theorem oom_add_fail_cells6 {Q : Post [i64]}
    {ctx poolPtr scrPtr res err x y x1m x1e x1sp y1m y1e y1sp : BitVec 64} {scrCap : Nat}
    {st stF : PoolState} {vx vy : ArfVal} {vex vey : Option Rat} {R : Mem 64 → Prop} {mF : Mem 64}
    (h112Le : 112 ≤ scrCap) (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (hwfF : stF.Wf) (hExtF : st.Extends stF)
    (hmF : (BiPool.At poolPtr stF ⋆
      cell64 scrPtr x1m ⋆ cell64 (scrPtr + 8#64) x1e ⋆ cell64 (scrPtr + 16#64) x1sp ⋆
      cell64 (scrPtr + 24#64) y1m ⋆ cell64 (scrPtr + 24#64 + 8#64) y1e ⋆
      cell64 (scrPtr + 24#64 + 16#64) y1sp ⋆ MagAt (scrPtr + 48#64) vex ⋆
      MagAt (scrPtr + 64#64) vey ⋆ MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆
      ArfSlot res ⋆ MagSlot err ⋆ ArfBinRest stF res x y vx vy ⋆
      cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 112#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 112)) ⋆
      region (scrPtr + 112#64) (scrCap - 112) ⋆ R) mF)
    (hQ0 : (ArbCtxPtrs ctx poolPtr stF scrPtr scrCap ⋆ ArfSlot res ⋆ MagSlot err ⋆
      ArfBinRest stF res x y vx vy ⋆ R)
      (storeMem (storeMem mF i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) →
      Q (0#64, ()) (storeMem (storeMem mF i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap))) :
    storeOk mF i64 (ctx + 8#64) ∧
    storeOk (storeMem mF i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
    Q (0#64, ()) (storeMem (storeMem mF i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
      (BitVec.ofNat 64 scrCap)) := by
  have hc := oom_add_drop_cells6 h112Le hcap58 (fperm% hmF :
    (cell64 scrPtr x1m ⋆ cell64 (scrPtr + 8#64) x1e ⋆ cell64 (scrPtr + 16#64) x1sp ⋆
      cell64 (scrPtr + 24#64) y1m ⋆ cell64 (scrPtr + 24#64 + 8#64) y1e ⋆
      cell64 (scrPtr + 24#64 + 16#64) y1sp ⋆ MagAt (scrPtr + 48#64) vex ⋆
      MagAt (scrPtr + 64#64) vey ⋆ MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆
      region (scrPtr + 112#64) (scrCap - 112) ⋆ _) mF)
  exact oom_add_restore_fail hcap58 hscrPos hscrFit hwfF hExtF (fperm% hc) hQ0

private theorem arf_add_inf_set_oom_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctx poolPtr scrPtr res err x y xsp : BitVec 64} {scrCap : Nat}
    {st : PoolState} {vx vy : ArfVal} {R : Mem 64 → Prop} {m : Mem 64}
    (hSet : Γ.Has "arf_set" arfSetAliasSpec) (hMagInf : Γ.Has "mag_inf" magInfSpec)
    (hwf : st.Wf) (hldx2 : loadVal m i64 (x + 16#64) = some xsp)
    (hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ MagSlot err ⋆ ArfBinPre st res x y vx vy ⋆
      R) m)
    (hQ1 : ∀ vr m1,
      (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArfAt st res vr ⋆ MagAt err none ⋆
        ArfBinRest st res x y vx vy ⋆ R) m1 → Q (1#64, ()) m1) :
    wp Γ Q X (.group (sig := [[]])
      (fun _ => .cons (fun _ =>
        Expr.call (as := [i64]) (bs := []) "mag_inf" (Arg.var err, ()) fun _ =>
          .ret (Arg.imm 1#64, ())) .nil)
      fun Js =>
        .let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var x, Arg.imm 16, ()) }
          fun p => .load i64 (Arg.var p.1) fun ld =>
            .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                    args := (Arg.var ld, Arg.imm 0, ()) } fun c =>
              .jnz (Arg.var c.1)
                (Expr.call (as := [i64, i64]) (bs := []) "arf_set"
                  (Arg.var res, Arg.var x, ()) fun _ => .jump Js.1 ())
                (Expr.call (as := [i64, i64]) (bs := []) "arf_set"
                  (Arg.var res, Arg.var y, ()) fun _ => .jump Js.1 ())) m := by
  refine wp_join0 (fun m1 => ∃ vr : ArfVal,
      (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArfAt st res vr ⋆ MagSlot err ⋆
        ArfBinRest st res x y vx vy ⋆ R) m1) ?_ ?_
  · intro _ m1 ⟨vr, hm1⟩; dsimp only [Blocks.get_here]; fcall! hMagInf; fsteps_straight
    exact hQ1 vr _ (by fperm)
  intro _ hJfin; fsteps_straight; refine wp_ld hldx2 ?_; fbranch _h1 _h2
  · obtain ⟨Ex, hmUx, hjoinX⟩ := arfBinPre_to_unaryPre_x
      (fperm% hm : (ArfBinPre st res x y vx vy ⋆ _) m)
    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vx, Ex ⋆ ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ MagSlot err ⋆ R, hwf,
      fperm% hmUx, fun m1 hm1 => by
        dsimp only; fsteps_straight
        have hj := hjoinX m1 _ (fperm% hm1 : (ArfUnaryRest st res x vx ⋆ Ex ⋆ _) m1)
        exact hJfin m1 ⟨vx, fperm% hj⟩⟩
  · obtain ⟨Ey, hmUy, hjoinY⟩ := arfBinPre_to_unaryPre_y
      (fperm% hm : (ArfBinPre st res x y vx vy ⋆ _) m)
    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vy, Ey ⋆ ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ MagSlot err ⋆ R, hwf,
      fperm% hmUy, fun m1 hm1 => by
        dsimp only; fsteps_straight
        have hj := hjoinY m1 _ (fperm% hm1 : (ArfUnaryRest st res y vy ⋆ Ey ⋆ _) m1)
        exact hJfin m1 ⟨vy, fperm% hj⟩⟩

private theorem oom_add_shl_sum_eq (za zb : Int) (ea eb : BitVec 64)
    (hsh : (ea - eb).toNat = (ea.toInt - eb.toInt).toNat) (hge : eb.toInt ≤ ea.toInt) :
    dyadicVal (za * ((2 ^ (ea - eb).toNat : Nat) : Int) + zb) eb.toInt =
      dyadicVal za ea.toInt + dyadicVal zb eb.toInt := by
  rw [← dyadicVal_add_same_exp]
  have h1 := dyadicVal_shift_int za (ea - eb).toNat ea.toInt
  rw [show ea.toInt - ((ea - eb).toNat : Int) = eb.toInt by omega] at h1
  rw [h1]

public section

theorem arf_add_err_oom_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hNan : Γ.Has "arf_nan" arfNanSpec)
    (hSet : Γ.Has "arf_set" arfSetAliasSpec)
    (hMagInf : Γ.Has "mag_inf" magInfSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hRoundOom : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrOomSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hShlOom : Γ.Has "arf_bi_shl" arfBiShlOomSpec)
    (hBiAddOom : Γ.Has "bi_add" biAddOomSpec) :
    ∀ xs m Q X, arfAddErrOomSpec xs m Q X → Func.wp Γ arf_add_err.body xs m Q X := by
  rintro ⟨ctx, res, err, x, y, prec, ⟨⟩⟩ m Q X
    ⟨poolPtr, scrPtr, st, scrCap, vx, vy, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arf_add_err, arf_add_err_body]
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (fperm% hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  obtain ⟨hrx, hry, hmSlot0⟩ :=
    arfBinPre_extract (fperm% hm : (ArfBinPre st res x y vx vy ⋆ _) m)
  obtain ⟨xm, xe, xsp, hwfX, hldx0, hldx1, hldx2⟩ := hrx
  obtain ⟨ym, ye, ysp, hwfY, hldy0, hldy1, hldy2⟩ := hry
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmU)) ?_
  have doNan : wp Γ Q X (Expr.call (as := [i64]) (bs := []) "arf_nan" (Arg.var res, ()) fun _ =>
      Expr.call (as := [i64]) (bs := []) "mag_inf" (Arg.var err, ()) fun _ =>
        .ret (Arg.imm 1#64, ())) m := by
    clear hm hmU; fcall! hNan; fcall! hMagInf; fsteps_straight
    exact (hQ 1#64 st .nan none _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
      rfl (fun _ _ _ _ _ => arfRatErrCovers_inf _ _) (by fperm)
  refine wp_join0_same (vx = .nan ∨ vy = .nan) (fun _ _ => by
    dsimp only [Blocks.get_here]; exact doNan) ?_
  intro _ hJnan
  fsteps_straight; refine wp_ld hldx2 ?_
  fbranch hxN _h; · fsteps_straight; exact hJnan (Or.inl ((arfWord_wf_nan_iff hwfX).mp hxN))
  fsteps_straight; refine wp_ld hldy2 ?_
  fbranch hyN _h; · fsteps_straight; exact hJnan (Or.inr ((arfWord_wf_nan_iff hwfY).mp hyN))
  refine wp_join0_same (xsp ≠ 0#64 ∨ ysp ≠ 0#64) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    refine wp_join0_same True ?_ ?_
    · intro _ _; dsimp only [Blocks.get_here]
      refine wp_join0_same True ?_ ?_
      · intro _ _; dsimp only [Blocks.get_here]
        exact arf_add_inf_set_oom_wp hSet hMagInf hwf hldx2 hm fun vr m1 hm1 =>
          (hQ 1#64 st vr none m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
            rfl (fun _ _ _ _ _ => arfRatErrCovers_inf _ _) hm1
      intro _ hJ2; fsteps_straight; refine wp_ld hldx2 ?_; fbranch _h1 _h2
      · fsteps_straight; refine wp_ld hldy2 ?_; fbranch _h3 _h4
        · exact doNan
        · fsteps_straight; exact hJ2 trivial
      · fsteps_straight; exact hJ2 trivial
    intro _ hJ1; fsteps_straight; refine wp_ld hldx2 ?_; fbranch _h1 _h2
    · fsteps_straight; refine wp_ld hldy2 ?_; fbranch _h3 _h4
      · exact doNan
      · fsteps_straight; exact hJ1 trivial
    · fsteps_straight; exact hJ1 trivial
  intro Jinf hJinf
  fsteps_straight; refine wp_ld hldx2 ?_; fbranch hxNF hxF
  · fsteps_straight; exact hJinf (Or.inl hxNF)
  fsteps_straight; refine wp_ld hldy2 ?_; fbranch hyNF hyF
  · fsteps_straight; exact hJinf (Or.inr hyNF)
  obtain ⟨qx, rfl⟩ := (arfWord_wf_finite_iff hwfX).mp hxF
  obtain ⟨qy, rfl⟩ := (arfWord_wf_finite_iff hwfY).mp hyF
  obtain ⟨_, zx, hdx, _, hxlo, hxhi, rfl⟩ := hwfX
  obtain ⟨_, zy, hdy, _, hylo, hyhi, rfl⟩ := hwfY
  fsteps_straight; refine wp_ld hldx0 ?_
  fbranch hx0 hxNz
  · have hzx0 : zx = 0 := (BigInt.Denotes.eq_one_iff hdx).mp hx0
    fsteps_straight; refine wp_ld hldy0 ?_; fsteps_straight; refine wp_ld hldy1 ?_
    exact arf_add_round_single_oom_wp hRoundOom hcap58 hscrPos hscrFit hwf
      hdy (by rw [hzx0, dyadicVal_zero_mant, Rat.zero_add]) (fperm% hmSlot0) hQ
  fsteps_straight; refine wp_ld hldy0 ?_
  fbranch hy0 hyNz
  · have hzy0 : zy = 0 := (BigInt.Denotes.eq_one_iff hdy).mp hy0
    fsteps_straight; refine wp_ld hldx0 ?_; fsteps_straight; refine wp_ld hldx1 ?_
    exact arf_add_round_single_oom_wp hRoundOom hcap58 hscrPos hscrFit hwf
      hdx (by rw [hzy0, dyadicVal_zero_mant, Rat.add_zero]) (fperm% hmSlot0) hQ
  -- Main path
  fjoin_vars (inv := fun _ m1 => m = m1); rotate_left
  · fbranch _h1 _h2
    · fsteps_straight; exact hJ _ m rfl
    · fsteps_straight; exact hJ _ m rfl
  rintro rfl
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmU)) ?_
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmU)) ?_; fsteps_straight
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := poolPtr) (s0 := scrPtr)
    (c0 := scrCap) (R := BiPool.At poolPtr st ⋆ MagSlot err ⋆ ArfBinPre st res x y _ _ ⋆ R)
    (fperm% hmU)
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 24) (by decide) (by decide)
    (by decide)
    ht0 fun p1 ok1 m1 h1T h1F ht1 => ?_
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 24) (by decide) (by decide)
    (by decide)
    ht1 fun p2 ok2 m2 h2T h2F ht2 => ?_
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 16) (by decide) (by decide)
    (by decide)
    ht2 fun p3 ok3 m3 h3T h3F ht3 => ?_
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 16) (by decide) (by decide)
    (by decide)
    ht3 fun p4 ok4 m4 h4T h4F ht4 => ?_
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 16) (by decide) (by decide)
    (by decide)
    ht4 fun p5 ok5 m5 h5T h5F ht5 => ?_
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 16) (by decide) (by decide)
    (by decide)
    ht5 fun p6 ok6 m6 h6T h6F ht6 => ?_
  refine wp_join0_same (ok6 = false) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap58 ht6
    obtain ⟨h1, h2, hctx⟩ := arbCtxPtrs_restore_hdr hcap58 hscrPos hscrFit (fperm% hmF :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
        BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆
        (MagSlot err ⋆ ArfBinPre st res x y _ _ ⋆ R)) m6)
    have hsr := (arfBinPre_extract (fperm% hctx :
      (ArfBinPre st res x y _ _ ⋆ _)
        (storeMem (storeMem m6 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
          (BitVec.ofNat 64 scrCap)))).2.2
    exact wp_store2_ret_and ⟨h1, h2,
      (hQ 0#64 st .nan none _ (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl (fperm% hsr)⟩
  intro Jaf hJaf
  have hok6F : ∀ {P : Prop}, (ok6 = true → ¬ P) → P → ok6 = false := by
    intro P hn hp; cases ok6; rfl; exact absurd hp (hn rfl)
  have h5' h := (h6T h).1; have h4' h := (h5T (h5' h)).1
  have h3' h := (h4T (h4' h)).1; have h2' h := (h3T (h3' h)).1
  have h1' h := (h2T (h2' h)).1
  fbranch hp10 hp1Nz; · fsteps_straight; exact hJaf (hok6F (fun h => (h1T (h1' h)).2.2) hp10)
  fbranch hp20 hp2Nz; · fsteps_straight; exact hJaf (hok6F (fun h => (h2T (h2' h)).2.2) hp20)
  fbranch hp30 hp3Nz; · fsteps_straight; exact hJaf (hok6F (fun h => (h3T (h3' h)).2.2) hp30)
  fbranch hp40 hp4Nz; · fsteps_straight; exact hJaf (hok6F (fun h => (h4T (h4' h)).2.2) hp40)
  fbranch hp50 hp5Nz; · fsteps_straight; exact hJaf (hok6F (fun h => (h5T (h5' h)).2.2) hp50)
  fbranch hp60 hp6Nz; · fsteps_straight; exact hJaf (hok6F (fun h => (h6T h).2.2) hp60)
  have hok6T : ok6 = true :=
    allocTrack_ok6 h1F h2F h3F h4F h5F h6F hp1Nz hp2Nz hp3Nz hp4Nz hp5Nz hp6Nz
  obtain ⟨hok5T, hp6Eq, _⟩ := h6T hok6T; obtain ⟨hok4T, hp5Eq, _⟩ := h5T hok5T
  obtain ⟨hok3T, hp4Eq, _⟩ := h4T hok4T; obtain ⟨hok2T, hp3Eq, _⟩ := h3T hok3T
  obtain ⟨hok1T, hp2Eq, _⟩ := h2T hok2T; obtain ⟨_, hp1Eq, _⟩ := h1T hok1T
  obtain ⟨u6, h112Le, hu6Eq, hm6⟩ := ht6; have hu6 : u6 = 112 := hu6Eq hok6T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hp1Eq
  simp only [Nat.zero_add, Nat.reduceAdd] at hp2Eq hp3Eq hp4Eq hp5Eq hp6Eq
  subst hu6; rcases hp1Eq.symm with rfl
  subst hp2Eq; subst hp3Eq; subst hp4Eq; subst hp5Eq; subst hp6Eq
  have hmSlots := oom_add_carve6 (fperm% hm6 : (region scrPtr 112 ⋆ _) m6)
  clear hm hmU hmSlot0 hm6
  rw [wp_let_add_eq]
  dsimp only [lift2, Arg.val]
  fjoin_vars (inv := fun _ mP => m6 = mP); rotate_left
  · fbranch _h1 _h2
    · fsteps_straight; exact hJ _ m6 rfl
    · fsteps_straight; exact hJ _ m6 rfl
  rintro rfl
  refine wp_join0 (fun mF => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 112#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 112)) ⋆ BiPool.At poolPtr stF ⋆
        region scrPtr scrCap ⋆ ArfSlot res ⋆ MagSlot err ⋆
        ArfBinRest stF res x y (.finite (dyadicVal zx xe.toInt))
          (.finite (dyadicVal zy ye.toInt)) ⋆ R) mF) ?_ ?_
  · intro _ mF ⟨stF, hwfF, hExtF, hmF⟩; dsimp only [Blocks.get_here]
    exact wp_store2_ret_and (oom_add_restore_fail hcap58 hscrPos hscrFit hwfF hExtF (fperm% hmF)
      ((hQ 0#64 stF .nan none _ (Or.inl rfl) hwfF hExtF).2 rfl))
  intro JrFail hJrFail
  obtain ⟨⟨xm6, xe6, _, hwfX6, hldx0_6, hldx1_6, _⟩, _, _⟩ :=
    arfBinPre_extract (fperm% hmSlots : (ArfBinPre st res x y _ _ ⋆ _) m6)
  obtain ⟨_, zx6, hdx6, _, _, _, hqx6⟩ := hwfX6
  fsteps_straight; refine wp_ld hldx0_6 ?_; fsteps_straight
  refine wp_ld hldx1_6 ?_; fsteps_straight
  refine wp_call_spec hRoundOom ?_; dsimp only [vals, Arg.val]
  refine ⟨st, zx6, _, hwf, hdx6, fperm% hmSlots,
    fun rc1 st1 vx1 vex m7 _ hwf1 hExt1 => ?_⟩
  constructor
  · intro h1 hcovX hm7; subst h1; dsimp only; rw [← hqx6] at hcovX; fguard
    have hm7m := arfBinPre_mono_sep hExt1 (fperm% hm7 : (ArfBinPre st res x y _ _ ⋆ _) m7)
    obtain ⟨_, ⟨ym7, ye7, _, hwfY7, hldy0_7, hldy1_7, _⟩, hm7Slot⟩ := arfBinPre_extract hm7m
    obtain ⟨_, zy7, hdy7, _, _, _, hqy7⟩ := hwfY7
    fsteps_straight; refine wp_ld hldy0_7 ?_; fsteps_straight
    refine wp_ld hldy1_7 ?_; fsteps_straight
    refine wp_call_spec hRoundOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, zy7, _, hwf1, hdy7, fperm% hm7Slot,
      fun rc2 st2 vy1 vey m8 _ hwf2 hExt2 => ?_⟩
    constructor
    · intro h1 hcovY hm8; subst h1; dsimp only; rw [← hqy7] at hcovY; fguard
      have hExt12 := PoolState.Extends.trans hExt1 hExt2
      have hm8r := arfBinRest_mono_sep hExt2 (fperm% hm8 : (ArfBinRest st1 res x y _ _ ⋆ _) m8)
      obtain ⟨x1m, x1e, x1sp, hwfX1, hm8u1⟩ :=
        arfAt_unpack (fperm% hm8r : (ArfAt st1 scrPtr vx1 ⋆ _) m8)
      obtain ⟨y1m, y1e, y1sp, hwfY1, hm8u⟩ :=
        arfAt_unpack (fperm% hm8u1 : (ArfAt st2 (scrPtr + 24#64) vy1 ⋆ _) m8)
      have hwfX1' := ArfWord.Wf.mono hExt2 hwfX1
      let C12 := cell64 scrPtr x1m ⋆ cell64 (scrPtr + 8#64) x1e ⋆ cell64 (scrPtr + 16#64) x1sp ⋆
        cell64 (scrPtr + 24#64) y1m ⋆ cell64 (scrPtr + 24#64 + 8#64) y1e ⋆
        cell64 (scrPtr + 24#64 + 16#64) y1sp
      have hfailC := fun {stF : PoolState} {mF : Mem 64} (hwfF : stF.Wf) (hExtF : st.Extends stF)
          (hmF : (BiPool.At poolPtr stF ⋆ C12 ⋆ MagAt (scrPtr + 48#64) vex ⋆
            MagAt (scrPtr + 64#64) vey ⋆
            MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆ ArfSlot res ⋆ MagSlot err ⋆
            ArfBinRest stF res x y (.finite (dyadicVal zx xe.toInt))
              (.finite (dyadicVal zy ye.toInt)) ⋆ cell64 ctx poolPtr ⋆
            cell64 (ctx + 8#64) (scrPtr + 112#64) ⋆
            cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 112)) ⋆
            region (scrPtr + 112#64) (scrCap - 112) ⋆ R) mF) =>
        oom_add_fail_cells6 (x1m := x1m) (x1e := x1e) (x1sp := x1sp) (y1m := y1m) (y1e := y1e)
          (y1sp := y1sp) (vex := vex) (vey := vey) (mF := mF) h112Le hcap58 hscrPos hscrFit hwfF
          hExtF (by dsimp only [C12] at hmF; fperm hmF)
          ((hQ 0#64 stF .nan none _ (Or.inl rfl) hwfF hExtF).2 rfl)
      have hldx10 : loadVal m8 i64 scrPtr = some x1m := loadVal_cell64 (fperm% hm8u)
      have hldx11 : loadVal m8 i64 (scrPtr + 8#64) = some x1e := loadVal_cell64 (fperm% hm8u)
      have hldx12 : loadVal m8 i64 (scrPtr + 16#64) = some x1sp := loadVal_cell64 (fperm% hm8u)
      have hldy10 : loadVal m8 i64 (scrPtr + 24#64) = some y1m := loadVal_cell64 (fperm% hm8u)
      have hldy11 : loadVal m8 i64 (scrPtr + 24#64 + 8#64) = some y1e := loadVal_cell64
        (fperm% hm8u)
      have hldy12 : loadVal m8 i64 (scrPtr + 24#64 + 16#64) = some y1sp := loadVal_cell64
        (fperm% hm8u)
      clear hm8 hm8r hm8u1
      refine wp_join0_same (x1sp ≠ 0#64 ∨ y1sp ≠ 0#64) ?_ ?_
      · intro _ _; dsimp only [Blocks.get_here]
        refine wp_call_spec hNan ?_; dsimp only [vals, Arg.val]
        refine ⟨st2, _, hwf2, fperm% hm8u, fun m8a hm8a => ?_⟩; dsimp only
        refine wp_call_spec hMagInf ?_; dsimp only [vals, Arg.val]
        refine ⟨_, fperm% hm8a, fun m8b hm8b => ?_⟩; dsimp only
        have h8c := oom_add_drop_cells6 h112Le hcap58 (fperm% hm8b :
          (cell64 scrPtr x1m ⋆ cell64 (scrPtr + 8#64) x1e ⋆ cell64 (scrPtr + 16#64) x1sp ⋆
            cell64 (scrPtr + 24#64) y1m ⋆ cell64 (scrPtr + 24#64 + 8#64) y1e ⋆
            cell64 (scrPtr + 24#64 + 16#64) y1sp ⋆ MagAt (scrPtr + 48#64) vex ⋆
            MagAt (scrPtr + 64#64) vey ⋆ MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆
            region (scrPtr + 112#64) (scrCap - 112) ⋆ _) m8b)
        exact wp_store2_ret_and (oom_add_restore_ok hcap58 hscrPos hscrFit (fperm% h8c)
          ((hQ 1#64 st2 .nan none _ (Or.inr rfl) hwf2 hExt12).1 rfl
            (fun _ _ _ _ _ => arfRatErrCovers_inf _ _)))
      intro Jnf hJnf
      fsteps_straight; refine wp_ld hldx12 ?_; fbranch h1nf h1f
      · fsteps_straight; exact hJnf (Or.inl h1nf)
      fsteps_straight; refine wp_ld hldy12 ?_; fbranch h2nf h2f
      · fsteps_straight; exact hJnf (Or.inr h2nf)
      obtain ⟨qx1, rfl⟩ := (arfWord_wf_finite_iff hwfX1').mp h1f
      obtain ⟨qy1, rfl⟩ := (arfWord_wf_finite_iff hwfY1).mp h2f
      obtain ⟨hx1sp, zx1, hdx1, hzx1_0, hx1lo, hx1hi, rfl⟩ := hwfX1'
      obtain ⟨hy1sp, zy1, hdy1, hzy1_0, hy1lo, hy1hi, rfl⟩ := hwfY1
      have hwfX1F : ArfWord.Wf st2 x1m x1e x1sp (.finite (dyadicVal zx1 x1e.toInt)) :=
        ⟨hx1sp, zx1, hdx1, hzx1_0, hx1lo, hx1hi, rfl⟩
      have hwfY1F : ArfWord.Wf st2 y1m y1e y1sp (.finite (dyadicVal zy1 y1e.toInt)) :=
        ⟨hy1sp, zy1, hdy1, hzy1_0, hy1lo, hy1hi, rfl⟩
      fsteps_straight; refine wp_ld hldx10 ?_; fcall! hBitlen
      fsteps_straight; refine wp_ld hldy10 ?_; fcall! hBitlen
      fsteps_straight; refine wp_ld hldx11 ?_; fsteps_straight; refine wp_ld hldy11 ?_
      fsteps_straight
      fjoin_vars (inv := fun px py _ _ m9 => m8 = m9 ∧
        ∃ (za zb : Int) (am ae bm be : BitVec 64),
          BigInt.Denotes st2 am za ∧ BigInt.Denotes st2 bm zb ∧
          -arfExpBound ≤ ae.toInt ∧ ae.toInt ≤ arfExpBound ∧
          -arfExpBound ≤ be.toInt ∧ be.toInt ≤ arfExpBound ∧
          ((px = scrPtr ∧ py = scrPtr + 24#64 ∧ am = x1m ∧ ae = x1e ∧ bm = y1m ∧ be = y1e) ∨
           (px = scrPtr + 24#64 ∧ py = scrPtr ∧ am = y1m ∧ ae = y1e ∧ bm = x1m ∧ be = x1e)) ∧
          dyadicVal za ae.toInt + dyadicVal zb be.toInt =
            dyadicVal zx1 x1e.toInt + dyadicVal zy1 y1e.toInt); rotate_left
      · fbranch _h1 _h2
        · fsteps_straight
          exact hJ (scrPtr + 24#64) scrPtr _ _ m8 ⟨rfl, zy1, zx1, y1m, y1e, x1m, x1e,
            hdy1, hdx1, hy1lo, hy1hi, hx1lo, hx1hi, Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
            Rat.add_comm _ _⟩
        · fsteps_straight
          exact hJ scrPtr (scrPtr + 24#64) _ _ m8 ⟨rfl, zx1, zy1, x1m, x1e, y1m, y1e,
            hdx1, hdy1, hx1lo, hx1hi, hy1lo, hy1hi, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      rintro ⟨rfl, za, zb, am, ae, bm, be, hda, hdb, haelo, haehi, hbelo, hbehi, hpair, hsumEq⟩
      obtain ⟨hldam, hldae, hldbm, hldbe⟩ := oom_add_pair_loads hpair (fperm% hm8u :
        (cell64 scrPtr x1m ⋆ cell64 (scrPtr + 8#64) x1e ⋆ cell64 (scrPtr + 16#64) x1sp ⋆
          cell64 (scrPtr + 24#64) y1m ⋆ cell64 (scrPtr + 24#64 + 8#64) y1e ⋆
          cell64 (scrPtr + 24#64 + 16#64) y1sp ⋆ _) m8)
      fbranch _h3 _h4
      · -- Large gap
        fsteps_straight; refine wp_ld hldam ?_; fsteps_straight; refine wp_ld hldae ?_
        fsteps_straight
        refine arf_add_large_gap_oom_wp (be := be) (vex := vex) (vey := vey)
          (H := ArfBinRest st2 res x y (.finite (dyadicVal zx xe.toInt))
            (.finite (dyadicVal zy ye.toInt)) ⋆ cell64 ctx poolPtr ⋆
            cell64 (ctx + 8#64) (scrPtr + 112#64) ⋆
            cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 112)) ⋆ R)
          hRoundOom hGetMag hMagAdd h112Le hcap58 hwf2
          hda hdb hdx1 hdy1 hwfX1F hwfY1F
          (by rcases hpair with ⟨_, h2, h3, h4, h5, h6⟩ | ⟨_, h2, h3, h4, h5, h6⟩
              · exact Or.inl ⟨h2, h3, h4, h5, h6⟩
              · exact Or.inr ⟨h2, h3, h4, h5, h6⟩) (fperm% hm8u)
          (fun st3 m9 hwf3 hExt3 hm9 => by
            have hm9r := arfBinRest_mono_sep hExt3
              (fperm% hm9 : (ArfBinRest st2 res x y _ _ ⋆ _) m9)
            exact oom_add_restore_fail hcap58 hscrPos hscrFit hwf3
              (PoolState.Extends.trans hExt12 hExt3) (fperm% hm9r)
              ((hQ 0#64 st3 .nan none _ (Or.inl rfl) hwf3
                (PoolState.Extends.trans hExt12 hExt3)).2 rfl))
          (fun st3 vr ve3 m13 hwf3 hExt3 ⟨vez, vym, ve1, ve2, hcovZ, hleYm, hleE1, hleE2,
            hleE3⟩ hm13 => by
            have hm13r := arfBinRest_mono_sep hExt3
              (fperm% hm13 : (ArfBinRest st2 res x y _ _ ⋆ _) m13)
            refine oom_add_restore_ok hcap58 hscrPos hscrFit (fperm% hm13r)
              ((hQ 1#64 st3 vr ve3 _ (Or.inr rfl) hwf3
                (PoolState.Extends.trans hExt12 hExt3)).1 rfl (fun qx' qy' hqx hqy _ => ?_))
            have hqx' := ArfVal.finite.inj hqx; have hqy' := ArfVal.finite.inj hqy
            subst hqx'; subst hqy'; dsimp only
            rcases hpair with ⟨_, _, rfl, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl, rfl⟩
            · rw [BigInt.Denotes.eq_unique hda hdx1] at hcovZ
              rw [BigInt.Denotes.eq_unique hdb hdy1] at hleYm
              exact arfRatErrCovers_combine4_gap hcovX hcovY hcovZ hleYm hleE1 hleE2 hleE3
            · rw [BigInt.Denotes.eq_unique hda hdy1] at hcovZ
              rw [BigInt.Denotes.eq_unique hdb hdx1] at hleYm
              have hleE1' : magLe (magAddOpt vey vex) ve1 := by
                cases vex <;> cases vey <;> cases ve1 <;> simp [magAddOpt,
                  magLe] at hleE1 ⊢ <;> grind
              rw [Rat.add_comm]
              exact arfRatErrCovers_combine4_gap hcovY hcovX hcovZ hleYm hleE1' hleE2 hleE3)
      · -- Small gap
        rw [wp_let_sext_eq]
        fjoin_vars (inv := fun sm se m9 => ∃ (st3 : PoolState) (zsm : Int),
          st3.Wf ∧ st2.Extends st3 ∧
          (sm = 0#64 ∨ (BigInt.Denotes st3 sm zsm ∧
            dyadicVal zsm se.toInt = dyadicVal za ae.toInt + dyadicVal zb be.toInt)) ∧
          (BiPool.At poolPtr st3 ⋆ C12 ⋆ MagAt (scrPtr + 48#64) vex ⋆ MagAt (scrPtr + 64#64) vey ⋆
            MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆ ArfSlot res ⋆ MagSlot err ⋆
            ArfBinRest st3 res x y (.finite (dyadicVal zx xe.toInt))
              (.finite (dyadicVal zy ye.toInt)) ⋆ cell64 ctx poolPtr ⋆
            cell64 (ctx + 8#64) (scrPtr + 112#64) ⋆
            cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 112)) ⋆
            region (scrPtr + 112#64) (scrCap - 112) ⋆ R) m9); rotate_left
        · fsteps_straight; refine wp_ld hldae ?_; fsteps_straight; refine wp_ld hldbe ?_
          fbranch haeGe haeLt
          · have hshN : (ae - be).toNat = (ae.toInt - be.toInt).toNat := by
              have hi := bv64_toInt_sub_small (a := ae) (c := be)
                (by unfold arfExpBound at *; omega) (by unfold arfExpBound at *; omega)
              have := (ae - be).toInt_eq_toNat_cond; omega
            fsteps_straight; refine wp_ld hldae ?_; fsteps_straight; refine wp_ld hldbe ?_
            fsteps_straight; refine wp_ld hldam ?_; fsteps_straight
            refine wp_call_spec hShlOom ?_; dsimp only [vals, Arg.val, lift2]
            refine ⟨st2, za, _, hwf2, hda, fperm% hm8u,
              fun xs st2a m8a hwf2a hExt2a _ hxsSpec hm8a => ?_⟩
            dsimp only
            have hm8ar := arfBinRest_mono_sep hExt2a
              (fperm% hm8a : (ArfBinRest st2 res x y _ _ ⋆ _) m8a)
            fbranch hxs0 hxsNz
            · exact wp_store2_ret_and (hfailC hwf2a (PoolState.Extends.trans hExt12 hExt2a)
                (by dsimp only [C12]; fperm hm8ar))
            have hdenXs := hxsSpec.resolve_left hxsNz
            obtain ⟨_, _, hldbm8, hldbe8⟩ := oom_add_pair_loads hpair (fperm% hm8ar :
              (cell64 scrPtr x1m ⋆ cell64 (scrPtr + 8#64) x1e ⋆ cell64 (scrPtr + 16#64) x1sp ⋆
                cell64 (scrPtr + 24#64) y1m ⋆ cell64 (scrPtr + 24#64 + 8#64) y1e ⋆
                cell64 (scrPtr + 24#64 + 16#64) y1sp ⋆ _) m8a)
            fsteps_straight; refine wp_ld hldbm8 ?_; fsteps_straight
            refine wp_call_spec hBiAddOom ?_; dsimp only [vals, Arg.val]
            refine ⟨st2a, za * ((2 ^ (ae - be).toNat : Nat) : Int), zb, _, hwf2a, hdenXs,
              BigInt.Denotes.mono hExt2a hdb, fperm% hm8ar,
              fun sm st3 m9 hwf3 hExt3 hsmSpec hm9 => ?_⟩
            dsimp only
            have hm9r := arfBinRest_mono_sep hExt3
              (fperm% hm9 : (ArfBinRest st2a res x y _ _ ⋆ _) m9)
            obtain ⟨_, _, _, hldbe9⟩ := oom_add_pair_loads hpair (fperm% hm9r :
              (cell64 scrPtr x1m ⋆ cell64 (scrPtr + 8#64) x1e ⋆ cell64 (scrPtr + 16#64) x1sp ⋆
                cell64 (scrPtr + 24#64) y1m ⋆ cell64 (scrPtr + 24#64 + 8#64) y1e ⋆
                cell64 (scrPtr + 24#64 + 16#64) y1sp ⋆ _) m9)
            fsteps_straight; refine wp_ld hldbe9 ?_; fsteps_straight
            refine hJ sm be m9 ⟨st3, za * ((2 ^ (ae - be).toNat : Nat) : Int) + zb, hwf3,
              PoolState.Extends.trans hExt2a hExt3, ?_, by dsimp only [C12]; fperm hm9r⟩
            rcases hsmSpec with rfl | hd
            · exact Or.inl rfl
            · exact Or.inr ⟨hd, oom_add_shl_sum_eq za zb ae be hshN haeGe⟩
          · have hshN : (be - ae).toNat = (be.toInt - ae.toInt).toNat := by
              have hi := bv64_toInt_sub_small (a := be) (c := ae)
                (by unfold arfExpBound at haelo haehi hbelo hbehi; omega)
                (by unfold arfExpBound at haelo haehi hbelo hbehi; omega)
              have := (be - ae).toInt_eq_toNat_cond; omega
            fsteps_straight; refine wp_ld hldbe ?_; fsteps_straight; refine wp_ld hldae ?_
            fsteps_straight; refine wp_ld hldbm ?_; fsteps_straight
            refine wp_call_spec hShlOom ?_; dsimp only [vals, Arg.val, lift2]
            refine ⟨st2, zb, _, hwf2, hdb, fperm% hm8u,
              fun ys st2a m8a hwf2a hExt2a _ hysSpec hm8a => ?_⟩
            dsimp only
            have hm8ar := arfBinRest_mono_sep hExt2a
              (fperm% hm8a : (ArfBinRest st2 res x y _ _ ⋆ _) m8a)
            fbranch hys0 hysNz
            · exact wp_store2_ret_and (hfailC hwf2a (PoolState.Extends.trans hExt12 hExt2a)
                (by dsimp only [C12]; fperm hm8ar))
            have hdenYs := hysSpec.resolve_left hysNz
            obtain ⟨hldam8, _, _, _⟩ := oom_add_pair_loads hpair (fperm% hm8ar :
              (cell64 scrPtr x1m ⋆ cell64 (scrPtr + 8#64) x1e ⋆ cell64 (scrPtr + 16#64) x1sp ⋆
                cell64 (scrPtr + 24#64) y1m ⋆ cell64 (scrPtr + 24#64 + 8#64) y1e ⋆
                cell64 (scrPtr + 24#64 + 16#64) y1sp ⋆ _) m8a)
            fsteps_straight; refine wp_ld hldam8 ?_; fsteps_straight
            refine wp_call_spec hBiAddOom ?_; dsimp only [vals, Arg.val]
            refine ⟨st2a, za, zb * ((2 ^ (be - ae).toNat : Nat) : Int), _, hwf2a,
              BigInt.Denotes.mono hExt2a hda, hdenYs, fperm% hm8ar,
              fun sm st3 m9 hwf3 hExt3 hsmSpec hm9 => ?_⟩
            dsimp only
            have hm9r := arfBinRest_mono_sep hExt3
              (fperm% hm9 : (ArfBinRest st2a res x y _ _ ⋆ _) m9)
            obtain ⟨_, hldae9, _, _⟩ := oom_add_pair_loads hpair (fperm% hm9r :
              (cell64 scrPtr x1m ⋆ cell64 (scrPtr + 8#64) x1e ⋆ cell64 (scrPtr + 16#64) x1sp ⋆
                cell64 (scrPtr + 24#64) y1m ⋆ cell64 (scrPtr + 24#64 + 8#64) y1e ⋆
                cell64 (scrPtr + 24#64 + 16#64) y1sp ⋆ _) m9)
            fsteps_straight; refine wp_ld hldae9 ?_; fsteps_straight
            refine hJ sm ae m9 ⟨st3, za + zb * ((2 ^ (be - ae).toNat : Nat) : Int), hwf3,
              PoolState.Extends.trans hExt2a hExt3, ?_, by dsimp only [C12]; fperm hm9r⟩
            rcases hsmSpec with rfl | hd
            · exact Or.inl rfl
            · exact Or.inr ⟨hd, by
                rw [Int.add_comm, Rat.add_comm]
                exact oom_add_shl_sum_eq zb za be ae hshN (by omega)⟩
        rintro ⟨st3, zsm, hwf3, hExt3, hsmSpec, hm9⟩
        have hExtAll3 := PoolState.Extends.trans hExt12 hExt3
        fbranch hsm0 hsmNz
        · exact wp_store2_ret_and (hfailC hwf3 hExtAll3 (fperm% hm9))
        obtain ⟨hdenSm, hsmEq⟩ := hsmSpec.resolve_left hsmNz
        refine arf_add_small_tail_oom_wp (vex := vex) (vey := vey)
          (H := ArfBinRest st3 res x y (.finite (dyadicVal zx xe.toInt))
            (.finite (dyadicVal zy ye.toInt)) ⋆ cell64 ctx poolPtr ⋆
            cell64 (ctx + 8#64) (scrPtr + 112#64) ⋆
            cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 112)) ⋆ R)
          hRoundOom hMagAdd h112Le hcap58 hwf3 hdenSm
          (by dsimp only [C12] at hm9; fperm hm9)
          (fun st4 vr ve2 m12 hwf4 hExt4 ⟨vez, ve1, hcovZ, hle1, hle2⟩ hm12 => by
            have hm12r := arfBinRest_mono_sep hExt4
              (fperm% hm12 : (ArfBinRest st3 res x y _ _ ⋆ _) m12)
            refine oom_add_restore_ok hcap58 hscrPos hscrFit (fperm% hm12r)
              ((hQ 1#64 st4 vr ve2 _ (Or.inr rfl) hwf4
                (PoolState.Extends.trans hExtAll3 hExt4)).1 rfl (fun qx' qy' hqx hqy _ => ?_))
            have hqx' := ArfVal.finite.inj hqx; have hqy' := ArfVal.finite.inj hqy
            subst hqx'; subst hqy'; dsimp only; rw [hsmEq, hsumEq] at hcovZ
            exact arfRatErrCovers_combine3 hcovX hcovY hcovZ hle1 hle2)
          (fun st4 m10 hwf4 hExt4 hm10 => by
            have hm10r := arfBinRest_mono_sep hExt4
              (fperm% hm10 : (ArfBinRest st3 res x y _ _ ⋆ _) m10)
            exact oom_add_restore_fail hcap58 hscrPos hscrFit hwf4
              (PoolState.Extends.trans hExtAll3 hExt4) (fperm% hm10r)
              ((hQ 0#64 st4 .nan none _ (Or.inl rfl) hwf4
                (PoolState.Extends.trans hExtAll3 hExt4)).2 rfl))
    · intro h0 hm8; subst h0; dsimp only; fguard
      have hm8c := hm8
      fsep_apply [arfAt_to_slot (p := scrPtr), oom_magAt_to_slot_sep (p := scrPtr + 48#64),
        arfBinRest_mono_sep hExt2] at hm8c
      have h8d := oom_add_collapse6 h112Le hcap58 (fperm% hm8c :
        (ArfSlot scrPtr ⋆ ArfSlot (scrPtr + 24#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
          MagSlot (scrPtr + 64#64) ⋆ MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆
          region (scrPtr + 112#64) (scrCap - 112) ⋆ _) m8)
      fsteps_straight; exact hJrFail m8 ⟨st2, hwf2, PoolState.Extends.trans hExt1 hExt2,
        fperm% h8d⟩
  · intro h0 hm7; subst h0; dsimp only; fguard
    have h7s := (arfBinPre_extract (arfBinPre_mono_sep hExt1
      (fperm% hm7 : (ArfBinPre st res x y _ _ ⋆ _) m7))).2.2
    have h7c := oom_add_collapse6 h112Le hcap58 (fperm% h7s :
      (ArfSlot scrPtr ⋆ ArfSlot (scrPtr + 24#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
        MagSlot (scrPtr + 64#64) ⋆ MagSlot (scrPtr + 80#64) ⋆ MagSlot (scrPtr + 96#64) ⋆
        region (scrPtr + 112#64) (scrCap - 112) ⋆ _) m7)
    fsteps_straight; exact hJrFail m7 ⟨st1, hwf1, hExt1, fperm% h7c⟩

theorem arf_sub_err_oom_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hNegOom : Γ.Has "arf_neg" arfNegOomSpec)
    (hAddOom : Γ.Has "arf_add_err" arfAddErrOomSpec) :
    ∀ xs m Q X, arfSubErrOomSpec xs m Q X → Func.wp Γ arf_sub_err.body xs m Q X := by
  rintro ⟨ctx, res, err, x, y, prec, ⟨⟩⟩ m Q X
    ⟨poolPtr, scrPtr, st, scrCap, vx, vy, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arf_sub_err, arf_sub_err_body]
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (fperm% hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmU)) ?_
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmU)) ?_; fsteps_straight
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr, scrCap,
    BiPool.At poolPtr st ⋆ MagSlot err ⋆ ArfBinPre st res x y vx vy ⋆ R,
    hcap58, hscrPos, hscrFit, fperm% hmU, fun ny m1 hny => ?_⟩
  dsimp only
  rcases hny with ⟨rfl, hm1⟩ | ⟨hnyEq, hnyNz, h24Le, hm1⟩
  · fguard; fsteps_straight
    have hctx := arbCtxPtrs_pack hcap58 hscrPos hscrFit (fperm% hm1 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st ⋆
        region scrPtr scrCap ⋆ (MagSlot err ⋆ ArfBinPre st res x y vx vy ⋆ R)) m1)
    have hsr := (arfBinPre_extract (fperm% hctx : (ArfBinPre st res x y vx vy ⋆ _) m1)).2.2
    exact (hQ 0#64 st .nan none m1 (Or.inl rfl) hwf (PoolState.Extends.refl st)).2
      rfl (fperm% hsr)
  rcases hnyEq.symm with rfl
  have hal24 : (((if (24 : BitVec 64).toNat = 0 then 8 else (24 : BitVec 64).toNat) + 7) / 8) * 8 =
      24 := by decide
  rw [hal24] at h24Le hm1
  fbranch h0 _h; · exact absurd h0 hnyNz
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hm1)) ?_; fsteps_straight
  have hmSlot := sep_mono (P' := ArfSlot scrPtr) (fun _ h => region24_to_arfSlot h)
    (fperm% hm1 : (region scrPtr 24 ⋆ _) m1)
  have hscrNeRes : scrPtr ≠ res := fun h => by
    subst h
    have hm1' := (arfBinPre_extract (fperm% hmSlot : (ArfBinPre st scrPtr x y vx vy ⋆ _) m1)).2.2
    obtain ⟨w0, _, _, hw1⟩ := arfSlot_unpack (fperm% hm1' : (ArfSlot scrPtr ⋆ _) m1)
    obtain ⟨v0, _, _, hw2⟩ := arfSlot_unpack (fperm% hw1 : (ArfSlot scrPtr ⋆ _) m1)
    exact oom_cell64_disjoint (fperm% hw2 : (cell64 scrPtr w0 ⋆ cell64 scrPtr v0 ⋆ _) m1)
  have hscrNeX : scrPtr ≠ x := fun h => by
    subst h
    obtain ⟨⟨xm, _, _, _, _, _, _⟩, _⟩ :=
      arfBinPre_extract (fperm% hmSlot : (ArfBinPre st res scrPtr y vx vy ⋆ _) m1)
    obtain ⟨_, hmUx, _⟩ := arfBinPre_to_unaryPre_x
      (fperm% hmSlot : (ArfBinPre st res scrPtr y vx vy ⋆ _) m1)
    unfold ArfUnaryPre at hmUx
    by_cases hrx : res = scrPtr
    · exact hscrNeRes hrx.symm
    · simp only [hrx, ↓reduceIte] at hmUx
      obtain ⟨w1, _, _, _, hu⟩ := arfAt_unpack (fperm% hmUx : (ArfAt st scrPtr vx ⋆ _) m1)
      obtain ⟨w2, _, _, hs⟩ := arfSlot_unpack (fperm% hu : (ArfSlot scrPtr ⋆ _) m1)
      exact oom_cell64_disjoint (fperm% hs : (cell64 scrPtr w1 ⋆ cell64 scrPtr w2 ⋆ _) m1)
  have hscrNeY : scrPtr ≠ y := fun h => by
    subst h
    obtain ⟨_, hmUy, _⟩ := arfBinPre_to_unaryPre_y
      (fperm% hmSlot : (ArfBinPre st res x scrPtr vx vy ⋆ _) m1)
    unfold ArfUnaryPre at hmUy
    by_cases hry : res = scrPtr
    · exact hscrNeRes hry.symm
    · simp only [hry, ↓reduceIte] at hmUy
      obtain ⟨w1, _, _, _, hu⟩ := arfAt_unpack (fperm% hmUy : (ArfAt st scrPtr vy ⋆ _) m1)
      obtain ⟨w2, _, _, hs⟩ := arfSlot_unpack (fperm% hu : (ArfSlot scrPtr ⋆ _) m1)
      exact oom_cell64_disjoint (fperm% hs : (cell64 scrPtr w1 ⋆ cell64 scrPtr w2 ⋆ _) m1)
  -- Negate `y` into `scrPtr` (disjoint from `y`!)
  let Tail := cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 24#64) ⋆
    cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 24)) ⋆
    region (scrPtr + 24#64) (scrCap - 24) ⋆ MagSlot err ⋆ R
  have hnegStep : ∀ {mN : Mem 64}, (BiPool.At poolPtr st ⋆ ArfSlot scrPtr ⋆
      ArfBinPre st res x y vx vy ⋆ Tail) mN →
      ∃ (RestY : PoolState → Mem 64 → Prop),
        (∀ s1 s2 mx, s1.Extends s2 → RestY s1 mx → RestY s2 mx) ∧
        (BiPool.At poolPtr st ⋆ ArfUnaryPre st scrPtr y vy ⋆ RestY st) mN ∧
        (∀ s' mx, (ArfAt s' y vy ⋆ RestY s') mx → (ArfBinPre s' res x y vx vy ⋆ Tail) mx) := by
    intro mN hmN
    unfold ArfBinPre at hmN ⊢; unfold ArfUnaryPre; simp only [hscrNeY, ↓reduceIte]
    by_cases h1 : res = x
    · subst h1; simp only [↓reduceIte] at hmN ⊢
      by_cases h2 : res = y
      · subst h2; simp only [↓reduceIte] at hmN ⊢
        obtain ⟨ma, mb, hu, hd, ⟨rfl, hma⟩, hmb⟩ :=
          sep_iff.mp (fperm% hmN : ((fun m' => vx = vy ∧ ArfAt st res vx m') ⋆ _) mN)
        have h0 : (ArfAt st res vx ⋆ (BiPool.At poolPtr st ⋆ ArfSlot scrPtr ⋆ Tail)) mN :=
          sep_iff.mpr ⟨ma, mb, hu, hd, hma, by dsimp only [Tail]; fperm hmb⟩
        refine ⟨fun _ => Tail, fun _ _ _ _ h => h,
          by dsimp only; fperm h0, fun s' mx hmx => ?_⟩
        dsimp only at hmx
        obtain ⟨mc, md, hu', hd', hmc, hmd⟩ := sep_iff.mp hmx
        exact sep_iff.mpr ⟨mc, md, hu', hd', ⟨rfl, hmc⟩, hmd⟩
      · simp only [h2, ↓reduceIte] at hmN ⊢
        refine ⟨fun s' => ArfAt s' res vx ⋆ Tail,
          fun _ s2 _ hE h => sep_mono (P' := ArfAt s2 res vx) (fun _ ha => ArfAt.mono hE ha) h,
          by dsimp only; fperm hmN,
          fun s' mx hmx => by dsimp only at hmx; fperm hmx⟩
    · simp only [h1, ↓reduceIte] at hmN ⊢
      by_cases h2 : res = y
      · subst h2; simp only [↓reduceIte] at hmN ⊢
        refine ⟨fun s' => ArfAt s' x vx ⋆ Tail,
          fun _ s2 _ hE h => sep_mono (P' := ArfAt s2 x vx) (fun _ ha => ArfAt.mono hE ha) h,
          by dsimp only; fperm hmN,
          fun s' mx hmx => by dsimp only at hmx; fperm hmx⟩
      · simp only [h2, ↓reduceIte] at hmN ⊢
        by_cases h3 : x = y
        · subst h3; simp only [↓reduceIte] at hmN ⊢
          let Qx : Mem 64 → Prop := fun m => vx = vy ∧ (ArfSlot res ⋆ ArfAt st x vx) m
          change (BiPool.At poolPtr st ⋆ ArfSlot scrPtr ⋆ Qx ⋆ Tail) mN at hmN
          obtain ⟨ma, mb, hu, hd, ⟨rfl, hma⟩, hmb⟩ :=
            sep_iff.mp (fperm% hmN : (Qx ⋆ (BiPool.At poolPtr st ⋆ ArfSlot scrPtr ⋆ Tail)) mN)
          have h0 : ((ArfSlot res ⋆ ArfAt st x vx) ⋆ (BiPool.At poolPtr st ⋆ ArfSlot scrPtr ⋆ Tail))
              mN := sep_iff.mpr ⟨ma, mb, hu, hd, hma, hmb⟩
          refine ⟨fun _ => ArfSlot res ⋆ Tail, fun _ _ _ _ h => h,
            by dsimp only; fperm h0, fun s' mx hmx => ?_⟩
          dsimp only at hmx
          obtain ⟨mc, md, hu', hd', hmc, hmd⟩ := sep_iff.mp
            (fperm% hmx : ((ArfSlot res ⋆ ArfAt s' x vx) ⋆ Tail) mx)
          exact sep_iff.mpr ⟨mc, md, hu', hd', ⟨rfl, hmc⟩, hmd⟩
        · simp only [h3, ↓reduceIte] at hmN ⊢
          refine ⟨fun s' => ArfSlot res ⋆ ArfAt s' x vx ⋆ Tail,
            fun s1 s2 mx hE h => by
              dsimp only at h ⊢
              have h1 := sep_mono (P' := ArfAt s2 x vx) (fun _ ha => ArfAt.mono hE ha)
                (fperm% h : (ArfAt s1 x vx ⋆ _) mx)
              dsimp only [Tail]; fperm h1,
            by dsimp only; fperm hmN,
            fun s' mx hmx => by dsimp only at hmx; fperm hmx⟩
  obtain ⟨RestY, hRestYMono, hm1Neg, hRestYBack⟩ := hnegStep (by
    dsimp only [Tail]; fperm hmSlot :
      (BiPool.At poolPtr st ⋆ ArfSlot scrPtr ⋆ ArfBinPre st res x y vx vy ⋆ Tail) m1)
  refine wp_call_spec hNegOom ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vy, RestY st, hwf, hm1Neg, fun rc1 st1 m2 _ hwf1 hExt1 => ?_⟩
  constructor
  · intro h1 hm2; subst h1; dsimp only; fguard
    unfold ArfUnaryRest at hm2; simp only [hscrNeY, ↓reduceIte] at hm2
    have hm2R := sep_mono (P' := RestY st1) (fun _ h => hRestYMono st st1 _ hExt1 h)
      (fperm% hm2 : (RestY st ⋆ _) m2)
    have hm2Back : (ArfBinPre st1 res x y vx vy ⋆ ArfAt st1 scrPtr vy.neg ⋆
        BiPool.At poolPtr st1 ⋆ cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 24#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 24)) ⋆
        region (scrPtr + 24#64) (scrCap - 24) ⋆ MagSlot err ⋆ R) m2 := by
      have h1 := sep_mono (P' := ArfBinPre st1 res x y vx vy ⋆ Tail)
        (fun _ h => hRestYBack st1 _ h) (fperm% hm2R : ((ArfAt st1 y vy ⋆ RestY st1) ⋆ _) m2)
      dsimp only [Tail] at h1; fperm h1
    obtain ⟨Extra, hExtraMono, hm2Add, hExtraBack⟩ :=
      arfBinPre_to_add_fresh_y hscrNeRes hscrNeX (fperm% hm2Back :
        (ArfBinPre st1 res x y vx vy ⋆ ArfAt st1 scrPtr vy.neg ⋆ _) m2)
    obtain ⟨hcap2, hpos2, hfit2⟩ := arb_ctxPtrs_sub_bounds hcap58 hscrPos hscrFit h24Le
    have hctx2 := arbCtxPtrs_pack hcap2 hpos2 hfit2 (fperm% hm2Add :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 24#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 24)) ⋆ BiPool.At poolPtr st1 ⋆
        region (scrPtr + 24#64) (scrCap - 24) ⋆
        (MagSlot err ⋆ ArfBinPre st1 res x scrPtr vx vy.neg ⋆ Extra st1 ⋆ R)) m2)
    refine wp_call_spec hAddOom ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 24#64, st1, scrCap - 24, vx, vy.neg, Extra st1 ⋆ R,
      hwf1, fperm% hctx2, fun rc2 st2 vr er m3 _ hwf2 hExt2 => ?_⟩
    have hExtAll := PoolState.Extends.trans hExt1 hExt2
    constructor
    · intro h1 hcov hm3; subst h1; dsimp only
      have hm3E := sep_mono (P' := Extra st2) (fun _ h => hExtraMono st1 st2 _ hExt2 h)
        (fperm% hm3 : (Extra st1 ⋆ _) m3)
      have hm3Back := hExtraBack st2 m3 _ (fperm% hm3E :
        (ArfBinRest st2 res x scrPtr vx vy.neg ⋆ Extra st2 ⋆ _) m3)
      have hm3R24 := arfAt_to_region24_sep (fperm% hm3Back : (ArfAt st2 scrPtr _ ⋆ _) m3)
      obtain ⟨hok1, hok2, hctxF⟩ :=
        arbCtxPtrs_restore_after_sub (sz := 24) hcap58 hscrPos hscrFit h24Le (fperm% hm3R24 :
            (ArbCtxPtrs ctx poolPtr st2 (scrPtr + 24#64) (scrCap - 24) ⋆ region scrPtr 24 ⋆
              (ArfAt st2 res vr ⋆ MagAt err er ⋆ ArfBinRest st2 res x y vx vy ⋆ R)) m3)
      exact wp_store2_ret_and ⟨hok1, hok2,
        (hQ 1#64 st2 vr er _ (Or.inr rfl) hwf2 hExtAll).1 rfl
          (fun qx qy hqx hqy _ => by
            have h1 := hcov qx (-qy) hqx (by rw [hqy]; rfl) trivial
            dsimp only at h1 ⊢; rwa [← Rat.sub_eq_add_neg] at h1) (fperm% hctxF)⟩
    · intro h0 hm3; subst h0; dsimp only
      have hm3E := sep_mono (P' := Extra st2) (fun _ h => hExtraMono st1 st2 _ hExt2 h)
        (fperm% hm3 : (Extra st1 ⋆ _) m3)
      have hm3Back := hExtraBack st2 m3 _ (fperm% hm3E :
        (ArfBinRest st2 res x scrPtr vx vy.neg ⋆ Extra st2 ⋆ _) m3)
      have hm3R24 := arfAt_to_region24_sep (fperm% hm3Back : (ArfAt st2 scrPtr _ ⋆ _) m3)
      obtain ⟨hok1, hok2, hctxF⟩ :=
        arbCtxPtrs_restore_after_sub (sz := 24) hcap58 hscrPos hscrFit h24Le (fperm% hm3R24 :
            (ArbCtxPtrs ctx poolPtr st2 (scrPtr + 24#64) (scrCap - 24) ⋆ region scrPtr 24 ⋆
              (ArfSlot res ⋆ MagSlot err ⋆ ArfBinRest st2 res x y vx vy ⋆ R)) m3)
      exact wp_store2_ret_and
        ⟨hok1, hok2, (hQ 0#64 st2 vr er _ (Or.inl rfl) hwf2 hExtAll).2 rfl (fperm% hctxF)⟩
  · intro h0 hm2; subst h0; dsimp only; fguard
    unfold ArfUnaryRest at hm2; simp only [hscrNeY, ↓reduceIte] at hm2
    have hm2R := sep_mono (P' := RestY st1) (fun _ h => hRestYMono st st1 _ hExt1 h)
      (fperm% hm2 : (RestY st ⋆ _) m2)
    have hm2Back := sep_mono (P' := ArfBinPre st1 res x y vx vy ⋆ Tail)
      (fun _ h => hRestYBack st1 _ h) (fperm% hm2R : ((ArfAt st1 y vy ⋆ RestY st1) ⋆ _) m2)
    dsimp only [Tail] at hm2Back
    have hm2Sr := (arfBinPre_extract (fperm% hm2Back : (ArfBinPre st1 res x y vx vy ⋆ _) m2)).2.2
    have h1 := arfSlot_to_region24_sep (fperm% hm2Sr : (ArfSlot scrPtr ⋆ _) m2)
    have hM := region_merge_eq (a := scrPtr) (n1 := 24) (n2 := scrCap - 24) (n := scrCap)
      (by omega) (by omega)
    have h2 : ((region scrPtr 24 ⋆ region (scrPtr + 24#64) (scrCap - 24)) ⋆
        (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 24#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 24)) ⋆ BiPool.At poolPtr st1 ⋆
          ArfSlot res ⋆ MagSlot err ⋆ ArfBinRest st1 res x y vx vy ⋆ R)) m2 := fperm% h1
    rw [hM] at h2
    obtain ⟨hok1, hok2, hctx⟩ := arbCtxPtrs_restore_hdr hcap58 hscrPos hscrFit (fperm% h2 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 24#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 24)) ⋆ BiPool.At poolPtr st1 ⋆
        region scrPtr scrCap ⋆ (ArfSlot res ⋆ MagSlot err ⋆ ArfBinRest st1 res x y vx vy ⋆ R)) m2)
    exact wp_store2_ret_and
      ⟨hok1, hok2, (hQ 0#64 st1 .nan none _ (Or.inl rfl) hwf1 hExt1).2 rfl (fperm% hctx)⟩

/-! ## 2. `arf_mul_err_oom_wp`, `arf_div_err_oom_wp`, `arf_set_fmpq_err_oom_wp`,
  `arf_sqrt_err_oom_wp` -/

theorem arf_mul_err_oom_wp (Γ : Env)
    (hNan : Γ.Has "arf_nan" arfNanSpec)
    (hPosInf : Γ.Has "arf_pos_inf" arfPosInfSpec)
    (hNegInf : Γ.Has "arf_neg_inf" arfNegInfSpec)
    (hZero : Γ.Has "arf_zero" arfZeroSpec)
    (hMagInf : Γ.Has "mag_inf" magInfSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hSgn : Γ.Has "arf_sgn" arfSgnReadsSpec)
    (hBiMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hRoundOom : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrOomSpec) :
    ∀ xs m Q X, arfMulErrOomSpec xs m Q X → Func.wp Γ arf_mul_err.body xs m Q X := by
  rintro ⟨ctx, res, err, x, y, prec, ⟨⟩⟩ m Q X
    ⟨poolPtr, scrPtr, st, scrCap, vx, vy, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arf_mul_err, arf_mul_err_body]
  obtain ⟨hrx, hry, hmSlot⟩ :=
    arfBinPre_extract (fperm% hm : (ArfBinPre st res x y vx vy ⋆ _) m)
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (fperm% hmSlot : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  obtain ⟨xm, xe, xsp, hwfX, hldx0, hldx1, hldx2⟩ := hrx
  obtain ⟨ym, ye, ysp, hwfY, hldy0, hldy1, hldy2⟩ := hry
  have hrx' : ArfReads st m x vx := ⟨xm, xe, xsp, hwfX, hldx0, hldx1, hldx2⟩
  have hry' : ArfReads st m y vy := ⟨ym, ye, ysp, hwfY, hldy0, hldy1, hldy2⟩
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmU)) ?_
  refine wp_join0_same (vx = .nan ∨ vy = .nan) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; clear hm hmU
    fcall! hNan; fcall! hMagInf; fsteps_straight
    exact (hQ 1#64 st .nan none _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
      rfl (fun _ _ _ _ _ => arfRatErrCovers_inf _ _) (by fperm)
  intro Jnan hJnan
  fsteps_straight; refine wp_ld hldx2 ?_
  fbranch hxN _h; · fsteps_straight; exact hJnan (Or.inl ((arfWord_wf_nan_iff hwfX).mp hxN))
  fsteps_straight; refine wp_ld hldy2 ?_
  fbranch hyN _h; · fsteps_straight; exact hJnan (Or.inr ((arfWord_wf_nan_iff hwfY).mp hyN))
  refine wp_join0_same (xsp ≠ 0#64 ∨ ysp ≠ 0#64) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    refine wp_call_spec hSgn ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vx, _, hwf, hrx', fperm% hmU, ?_⟩; dsimp only
    refine wp_call_spec hSgn ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vy, _, hwf, hry', fperm% hmU, ?_⟩; dsimp only
    refine wp_join0 (fun m1 => ∃ vr : ArfVal,
        (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArfAt st res vr ⋆ MagSlot err ⋆
          ArfBinRest st res x y vx vy ⋆ R) m1) ?_ ?_
    · intro _ m1 ⟨vr, hm1⟩; dsimp only [Blocks.get_here]; fcall! hMagInf; fsteps_straight
      exact (hQ 1#64 st vr none _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
        rfl (fun _ _ _ _ _ => arfRatErrCovers_inf _ _) (by fperm)
    intro Jinf hJinf
    refine wp_join0_same True ?_ ?_
    · intro _ _; dsimp only [Blocks.get_here]
      refine wp_call_spec hNan ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ MagSlot err ⋆
          ArfBinRest st res x y vx vy ⋆ R, hwf, fperm% hmSlot, fun m1 hm1 => by
        dsimp only; fsteps_straight; exact hJinf m1 ⟨.nan, fperm% hm1⟩⟩
    intro Jz hJz
    fbranch _h1 _h2; · fsteps_straight; exact hJz trivial
    fbranch _h3 _h4; · fsteps_straight; exact hJz trivial
    refine wp_join0 (fun m1 => ∃ vr : ArfVal,
        (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArfAt st res vr ⋆ MagSlot err ⋆
          ArfBinRest st res x y vx vy ⋆ R) m1) ?_ ?_
    · intro _ m1 h1; dsimp only [Blocks.get_here]; fsteps_straight; exact hJinf m1 h1
    intro Jpn hJpn
    fbranch _h5 _h6
    · refine wp_call_spec hPosInf ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ MagSlot err ⋆
          ArfBinRest st res x y vx vy ⋆ R, hwf, fperm% hmSlot, fun m1 hm1 => by
        dsimp only; fsteps_straight; exact hJpn m1 ⟨.posInf, fperm% hm1⟩⟩
    · refine wp_call_spec hNegInf ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ MagSlot err ⋆
          ArfBinRest st res x y vx vy ⋆ R, hwf, fperm% hmSlot, fun m1 hm1 => by
        dsimp only; fsteps_straight; exact hJpn m1 ⟨.negInf, fperm% hm1⟩⟩
  intro Ji hJi
  fsteps_straight; refine wp_ld hldx2 ?_; fbranch hxNF hxF
  · fsteps_straight; exact hJi (Or.inl hxNF)
  fsteps_straight; refine wp_ld hldy2 ?_; fbranch hyNF hyF
  · fsteps_straight; exact hJi (Or.inr hyNF)
  obtain ⟨qx, rfl⟩ := (arfWord_wf_finite_iff hwfX).mp hxF
  obtain ⟨qy, rfl⟩ := (arfWord_wf_finite_iff hwfY).mp hyF
  obtain ⟨_, zx, hdx, _, hxlo, hxhi, rfl⟩ := hwfX
  obtain ⟨_, zy, hdy, _, hylo, hyhi, rfl⟩ := hwfY
  refine wp_join0_same (zx = 0 ∨ zy = 0) ?_ ?_
  · intro _ hz; dsimp only [Blocks.get_here]; clear hm hmU
    fcall! hZero; fcall! hMagZero; fsteps_straight
    refine (hQ 1#64 st (.finite 0) (some 0) _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
      rfl (fun qx' qy' hqx hqy _ => ?_) (by fperm)
    have hqx' := ArfVal.finite.inj hqx; have hqy' := ArfVal.finite.inj hqy
    subst hqx'; subst hqy'; dsimp only
    rcases hz with rfl | rfl
    · rw [dyadicVal_zero_mant, Rat.zero_mul]; exact arfRatErrCovers_refl 0
    · rw [dyadicVal_zero_mant, Rat.mul_zero]; exact arfRatErrCovers_refl 0
  intro Jz hJz
  fsteps_straight; refine wp_ld hldx0 ?_
  fbranch hx0 _h; · fsteps_straight; exact hJz (Or.inl ((BigInt.Denotes.eq_one_iff hdx).mp hx0))
  fsteps_straight; refine wp_ld hldy0 ?_
  fbranch hy0 _h; · fsteps_straight; exact hJz (Or.inr ((BigInt.Denotes.eq_one_iff hdy).mp hy0))
  fsteps_straight; refine wp_ld hldx0 ?_; fsteps_straight; refine wp_ld hldx1 ?_
  fsteps_straight; refine wp_ld hldy0 ?_; fsteps_straight; refine wp_ld hldy1 ?_; fsteps_straight
  refine wp_call_spec hBiMulOom ?_; dsimp only [vals, Arg.val]
  refine ⟨st, zx, zy, cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
      ArfSlot res ⋆ MagSlot err ⋆ ArfBinRest st res x y _ _ ⋆ R,
    hwf, hdx, hdy, fperm% hmU, fun prod st1 m1 hwf1 hExt1 hres hm1 => ?_⟩
  dsimp only
  have hm1r := hm1; fsep_apply [ArfBinRest.mono hExt1] at hm1r
  fbranch h0 hprodNz
  · fsteps_straight
    have hc := arbCtxPtrs_pack hcap58 hscrPos hscrFit (fperm% hm1r :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st1 ⋆
        region scrPtr scrCap ⋆ (ArfSlot res ⋆ MagSlot err ⋆ ArfBinRest st1 res x y _ _ ⋆ R)) m1)
    exact (hQ 0#64 st1 .nan none m1 (Or.inl rfl) hwf1 hExt1).2 rfl (fperm% hc)
  have hdenP := hres.resolve_left hprodNz
  have haddE : (xe + ye).toInt = xe.toInt + ye.toInt :=
    bv64_toInt_add_small
      (by unfold arfExpBound at hxlo hxhi hylo hyhi; omega)
      (by unfold arfExpBound at hxlo hxhi hylo hyhi; omega)
  fsteps_straight
  refine wp_call_spec hRoundOom ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, zx * zy, cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ region scrPtr scrCap ⋆
      ArfBinRest st1 res x y _ _ ⋆ R, hwf1, hdenP, fperm% hm1r,
    fun rc st2 vr er m2 _ hwf2 hExt2 => ?_⟩
  have hExtAll := PoolState.Extends.trans hExt1 hExt2
  constructor
  · intro h1 hcov hm2; subst h1; dsimp only; fsteps_straight
    have hc := arbCtxPtrs_pack hcap58 hscrPos hscrFit (fperm% hm2 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st2 ⋆
        region scrPtr scrCap ⋆ (ArfAt st2 res vr ⋆ MagAt err er ⋆ ArfBinRest st1 res x y _ _ ⋆
          R)) m2)
    have hr := hc; fsep_apply [ArfBinRest.mono hExt2] at hr
    refine (hQ 1#64 st2 vr er m2 (Or.inr rfl) hwf2 hExtAll).1 rfl (fun qx' qy' hqx hqy _ => ?_)
      (fperm% hr)
    have hqx' := ArfVal.finite.inj hqx; have hqy' := ArfVal.finite.inj hqy
    subst hqx'; subst hqy'; dsimp only [lift2] at hcov ⊢
    rwa [haddE, ← dyadicVal_mul] at hcov
  · intro h0 hm2; subst h0; dsimp only; fsteps_straight
    have hc := arbCtxPtrs_pack hcap58 hscrPos hscrFit (fperm% hm2 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) scrPtr ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆ BiPool.At poolPtr st2 ⋆
        region scrPtr scrCap ⋆ (ArfSlot res ⋆ MagSlot err ⋆ ArfBinRest st1 res x y _ _ ⋆ R)) m2)
    have hr := hc; fsep_apply [ArfBinRest.mono hExt2] at hr
    exact (hQ 0#64 st2 vr er m2 (Or.inl rfl) hwf2 hExtAll).2 rfl (fperm% hr)


end

end LeanQbe.T.Examples.Flint.Proofs
