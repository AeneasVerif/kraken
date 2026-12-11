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
public import LeanQbe.T.Examples.Flint.Proofs.ArbCore
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Examples.Flint.Proofs.ArbArithHelpers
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
# FrameCalc WP Proofs for FLINT / Arb `arb` Arithmetic (`11` Fns) (`Proofs/ArbArith.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for all `11` algebraic arithmetic functions of `Flint/Src/Arb.lean`:
`arb_add`, `arb_sub`, `arb_mul`, `arb_sqr`, `arb_mul_si`, `arb_div`, `arb_div_si`, `arb_inv`,
`arb_sqrt`, `arb_pow_ui`, `arb_hypot`.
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

public section

/-! ## 1. `arb_add_wp` & `arb_sub_wp` (`19`–`20`) -/

theorem arb_add_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hArfAdd : Γ.Has "arf_add_err" arfAddErrOomSpec) :
    ∀ xs m Q X, arbAddFullSpec xs m Q X → Func.wp Γ arb_add.body xs m Q X := by
  rintro ⟨ctx, res, x, y, prec, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, vy, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_add, arb_add_body]
  obtain ⟨hrx, hry, hmSlot0⟩ :=
    arbBinPre_extract (by framecalc using hm : (ArbBinPre st res x y vx vy ⋆ _) m)
  refine wp_join0_same (vx = .indet ∨ vy = .indet) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbBinRest st res x y vx vy ⋆ R,
      hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
          rfl (fun _ _ _ _ _ => trivial) (fun _ h => absurd h (by decide)) (by framecalc using hm1)⟩
  intro _ hJind
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hxf _h
  · wp_unfold
    exact hJind (Or.inl (by
      cases vx with | indet => rfl | ball _ => simp [ArbVal.isFinite] at hxf))
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vy, hwf, hry, ?_⟩; dsimp only
  fbranch hyf _h
  · wp_unfold
    exact hJind (Or.inr (by
      cases vy with | indet => rfl | ball _ => simp [ArbVal.isFinite] at hyf))
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl (by assumption)
  obtain ⟨by_, rfl⟩ : ∃ by_, vy = .ball by_ := by
    cases vy with | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl (by assumption)
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine arb_ctx_alloc_one_wp hAlloc (sz := 32) (by decide) (by decide) (by decide)
    (by framecalc using hm)
    (fun mF hmF => by
      fbranch _h hne; rotate_left; · exact absurd rfl hne
      have hmS := (arbBinPre_extract
        (by framecalc using hmF : (ArbBinPre st res x y _ _ ⋆ _) mF)).2.2
      wp_unfold; exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf (PoolState.Extends.refl st)).2
        rfl (by framecalc using hmS))
    fun m1 _ _ _ h32Le hscrNz hm1 => ?_
  fbranch h0 _h; · exact absurd h0 hscrNz
  have hm1M := arith_carve_mag2 (by framecalc using hm1 : (region scrPtr 32 ⋆ _) m1)
  obtain ⟨hrx1, hry1, _⟩ :=
    arbBinPre_extract (by framecalc using hm1M : (ArbBinPre st res x y _ _ ⋆ _) m1)
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, hrmx⟩ := hrx1
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, hrmy⟩ := hry1
  wp_unfold; simp only [bv64_sext1_mul16]
  refine arith_wp_mag_add_reads hMagAdd hrmx hrmy
    (by framecalc using hm1M) fun vrxy m2 hleRxy hm2 => ?_
  obtain ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hm2Sp⟩ :=
    arbBinPre_split_arf (by framecalc using hm2 : (ArbBinPre st res x y _ _ ⋆ _) m2)
  refine wp_call_spec hArfAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 32#64, st, scrCap - 32, .finite bx.mid, .finite by_.mid, _,
    hwf, by framecalc using hm2Sp, fun ok st1 vr verr m3 h01 hwf1 hExt1 => ?_⟩
  have hRestore : ∀ (ok' : BitVec 64) (vres : ArbVal) (m4 : Mem 64),
      (ok' = 0#64 ∨ ok' = 1#64) →
      (ok' = 1#64 → ∀ rx ry, CReal.inBall rx bx → CReal.inBall ry by_ → vres.contains (rx + ry)) →
      ((if ok' = 1#64 then ArbAt st1 res vres else ArbSlot res) ⋆
        ArbCtxPtrs ctx poolPtr st1 (scrPtr + 32#64) (scrCap - 32) ⋆ region scrPtr 32 ⋆
        ArbBinRest st1 res x y (.ball bx) (.ball by_) ⋆ R) m4 →
      storeOk m4 i64 (ctx + 8#64) ∧
      storeOk (storeMem m4 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
      Q (ok', ()) (storeMem (storeMem m4 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := fun ok' vres m4 hok' hinc hm4 => by
    obtain ⟨hok1, hok2, hctxF⟩ :=
      arbCtxPtrs_restore_after_sub (sz := 32) hcap58 hscrPos hscrFit h32Le (by framecalc using hm4 :
        (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 32#64) (scrCap - 32) ⋆ region scrPtr 32 ⋆
          ((if ok' = 1#64 then ArbAt st1 res vres else ArbSlot res) ⋆
            ArbBinRest st1 res x y (.ball bx) (.ball by_) ⋆ R)) m4)
    refine ⟨hok1, hok2, ?_⟩
    rcases hok' with rfl | rfl
    · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hctxF
      exact (hQ 0#64 st1 .indet _ (Or.inl rfl) hwf1 hExt1).2 rfl (by framecalc using hctxF)
    · simp only [↓reduceIte] at hctxF
      exact (hQ 1#64 st1 vres _ (Or.inr rfl) hwf1 hExt1).1 rfl
        (fun rx ry hx hy _ => hinc rfl rx ry hx hy) (fun h => absurd h (by decide))
        (by framecalc using hctxF)
  constructor
  · intro h1 hcov hm3; subst h1; dsimp only
    refine wp_join0 (fun m4 => ∃ vres : ArbVal,
        (∀ rx ry, CReal.inBall rx bx → CReal.inBall ry by_ → vres.contains (rx + ry)) ∧
        (ArbAt st1 res vres ⋆ ArbCtxPtrs ctx poolPtr st1 (scrPtr + 32#64) (scrCap - 32) ⋆
          region scrPtr 32 ⋆ ArbBinRest st1 res x y (.ball bx) (.ball by_) ⋆ R) m4)
      (fun _ m4 ⟨vres, hinc, hm4⟩ => by
        dsimp only [Blocks.get_here]; wp_unfold
        exact hRestore 1#64 vres m4 (Or.inr rfl) (fun _ => hinc)
          (by simp only [↓reduceIte]; exact hm4)) ?_
    intro _ hJ
    fbranch _h hne; rotate_left; · exact absurd hne (by decide)
    have hcov' := hcov bx.mid by_.mid rfl rfl trivial
    wp_unfold; simp only [bv64_sext1_mul16]
    refine arith_wp_mag_add_reads hMagAdd (MagReads.of_magAt (by framecalc using hm3))
      (MagReads.of_magAt (by framecalc using hm3)) (by framecalc using hm3)
      fun vrad m4 hleRad hm4 => ?_
    obtain ⟨vres, hrel, hm4p⟩ := arbAt_pack_auto (by framecalc using hm4 :
      (ArfAt st1 res vr ⋆ MagAt (res + 24#64) vrad ⋆ _) m4)
    have hm4r := arbBinRest_join_arf (vx := .ball bx) (vy := .ball by_) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (by framecalc using hm4p :
        (ArfBinRest st1 res x y (.finite bx.mid) (.finite by_.mid) ⋆
          MagBinRest (res + 24#64) (x + 24#64) (y + 24#64) (some bx.rad) (some by_.rad) ⋆ _) m4)
    refine wp_arb_normalize_fin hFin hIndet hwf1 (by framecalc using hm4r) fun m5 hm5 => ?_
    have hm5s1 := arith_magAt_to_slot_sep (by framecalc using hm5 : (MagAt scrPtr _ ⋆ _) m5)
    have hm5s2 :=
      arith_magAt_to_slot_sep (by framecalc using hm5s1 : (MagAt (scrPtr + 16#64) _ ⋆ _) m5)
    have hm5R := arith_collapse_mag2 (p := scrPtr)
      (by framecalc using hm5s2 : (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ _) m5)
    wp_unfold; exact hJ m5 ⟨vres, fun rx ry hx hy =>
      arb_add_ball_sound hcov' hleRxy hleRad hrel hx hy, by framecalc using hm5R⟩
  · intro h0 hm3; subst h0; dsimp only
    refine wp_join0 (fun m4 => (ArbSlot res ⋆
        ArbCtxPtrs ctx poolPtr st1 (scrPtr + 32#64) (scrCap - 32) ⋆ region scrPtr 32 ⋆
        ArbBinRest st1 res x y (.ball bx) (.ball by_) ⋆ R) m4)
      (fun _ m4 hm4 => by
        dsimp only [Blocks.get_here]; wp_unfold
        exact hRestore 0#64 .indet m4 (Or.inl rfl) (fun h => absurd h (by decide))
          (by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hm4)) ?_
    intro _ hJ
    fbranch h0' _h; · exact absurd rfl h0'
    have hm3s := arb_slot_pack
      (by framecalc using hm3 : (ArfSlot res ⋆ MagSlot (res + 24#64) ⋆ _) m3)
    have hm3r := arbBinRest_join_arf (vx := .ball bx) (vy := .ball by_) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (by framecalc using hm3s :
        (ArfBinRest st1 res x y (.finite bx.mid) (.finite by_.mid) ⋆
          MagBinRest (res + 24#64) (x + 24#64) (y + 24#64) (some bx.rad) (some by_.rad) ⋆ _) m3)
    have hm3m :=
      arith_magAt_to_slot_sep (by framecalc using hm3r : (MagAt (scrPtr + 16#64) _ ⋆ _) m3)
    have hm3R := arith_collapse_mag2 (p := scrPtr)
      (by framecalc using hm3m : (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ _) m3)
    wp_unfold; exact hJ m3 (by framecalc using hm3R)

theorem arb_sub_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hArfSub : Γ.Has "arf_sub_err" arfSubErrOomSpec) :
    ∀ xs m Q X, arbSubFullSpec xs m Q X → Func.wp Γ arb_sub.body xs m Q X := by
  rintro ⟨ctx, res, x, y, prec, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, vy, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_sub, arb_sub_body]
  obtain ⟨hrx, hry, hmSlot0⟩ :=
    arbBinPre_extract (by framecalc using hm : (ArbBinPre st res x y vx vy ⋆ _) m)
  refine wp_join0_same (vx = .indet ∨ vy = .indet) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbBinRest st res x y vx vy ⋆ R,
      hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
          rfl (fun _ _ _ _ _ => trivial) (fun _ h => absurd h (by decide)) (by framecalc using hm1)⟩
  intro _ hJind
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hxf _h
  · wp_unfold
    exact hJind (Or.inl (by
      cases vx with | indet => rfl | ball _ => simp [ArbVal.isFinite] at hxf))
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vy, hwf, hry, ?_⟩; dsimp only
  fbranch hyf _h
  · wp_unfold
    exact hJind (Or.inr (by
      cases vy with | indet => rfl | ball _ => simp [ArbVal.isFinite] at hyf))
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl (by assumption)
  obtain ⟨by_, rfl⟩ : ∃ by_, vy = .ball by_ := by
    cases vy with | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl (by assumption)
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine arb_ctx_alloc_one_wp hAlloc (sz := 32) (by decide) (by decide) (by decide)
    (by framecalc using hm)
    (fun mF hmF => by
      fbranch _h hne; rotate_left; · exact absurd rfl hne
      have hmS := (arbBinPre_extract
        (by framecalc using hmF : (ArbBinPre st res x y _ _ ⋆ _) mF)).2.2
      wp_unfold; exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf (PoolState.Extends.refl st)).2
        rfl (by framecalc using hmS))
    fun m1 _ _ _ h32Le hscrNz hm1 => ?_
  fbranch h0 _h; · exact absurd h0 hscrNz
  have hm1M := arith_carve_mag2 (by framecalc using hm1 : (region scrPtr 32 ⋆ _) m1)
  obtain ⟨hrx1, hry1, _⟩ :=
    arbBinPre_extract (by framecalc using hm1M : (ArbBinPre st res x y _ _ ⋆ _) m1)
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, hrmx⟩ := hrx1
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, hrmy⟩ := hry1
  wp_unfold; simp only [bv64_sext1_mul16]
  refine arith_wp_mag_add_reads hMagAdd hrmx hrmy
    (by framecalc using hm1M) fun vrxy m2 hleRxy hm2 => ?_
  obtain ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hm2Sp⟩ :=
    arbBinPre_split_arf (by framecalc using hm2 : (ArbBinPre st res x y _ _ ⋆ _) m2)
  refine wp_call_spec hArfSub ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 32#64, st, scrCap - 32, .finite bx.mid, .finite by_.mid, _,
    hwf, by framecalc using hm2Sp, fun ok st1 vr verr m3 h01 hwf1 hExt1 => ?_⟩
  have hRestore : ∀ (ok' : BitVec 64) (vres : ArbVal) (m4 : Mem 64),
      (ok' = 0#64 ∨ ok' = 1#64) →
      (ok' = 1#64 → ∀ rx ry, CReal.inBall rx bx → CReal.inBall ry by_ → vres.contains (rx - ry)) →
      ((if ok' = 1#64 then ArbAt st1 res vres else ArbSlot res) ⋆
        ArbCtxPtrs ctx poolPtr st1 (scrPtr + 32#64) (scrCap - 32) ⋆ region scrPtr 32 ⋆
        ArbBinRest st1 res x y (.ball bx) (.ball by_) ⋆ R) m4 →
      storeOk m4 i64 (ctx + 8#64) ∧
      storeOk (storeMem m4 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
      Q (ok', ()) (storeMem (storeMem m4 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := fun ok' vres m4 hok' hinc hm4 => by
    obtain ⟨hok1, hok2, hctxF⟩ :=
      arbCtxPtrs_restore_after_sub (sz := 32) hcap58 hscrPos hscrFit h32Le (by framecalc using hm4 :
        (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 32#64) (scrCap - 32) ⋆ region scrPtr 32 ⋆
          ((if ok' = 1#64 then ArbAt st1 res vres else ArbSlot res) ⋆
            ArbBinRest st1 res x y (.ball bx) (.ball by_) ⋆ R)) m4)
    refine ⟨hok1, hok2, ?_⟩
    rcases hok' with rfl | rfl
    · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hctxF
      exact (hQ 0#64 st1 .indet _ (Or.inl rfl) hwf1 hExt1).2 rfl (by framecalc using hctxF)
    · simp only [↓reduceIte] at hctxF
      exact (hQ 1#64 st1 vres _ (Or.inr rfl) hwf1 hExt1).1 rfl
        (fun rx ry hx hy _ => hinc rfl rx ry hx hy) (fun h => absurd h (by decide))
        (by framecalc using hctxF)
  constructor
  · intro h1 hcov hm3; subst h1; dsimp only
    refine wp_join0 (fun m4 => ∃ vres : ArbVal,
        (∀ rx ry, CReal.inBall rx bx → CReal.inBall ry by_ → vres.contains (rx - ry)) ∧
        (ArbAt st1 res vres ⋆ ArbCtxPtrs ctx poolPtr st1 (scrPtr + 32#64) (scrCap - 32) ⋆
          region scrPtr 32 ⋆ ArbBinRest st1 res x y (.ball bx) (.ball by_) ⋆ R) m4)
      (fun _ m4 ⟨vres, hinc, hm4⟩ => by
        dsimp only [Blocks.get_here]; wp_unfold
        exact hRestore 1#64 vres m4 (Or.inr rfl) (fun _ => hinc)
          (by simp only [↓reduceIte]; exact hm4)) ?_
    intro _ hJ
    fbranch _h hne; rotate_left; · exact absurd hne (by decide)
    have hcov' := hcov bx.mid by_.mid rfl rfl trivial
    wp_unfold; simp only [bv64_sext1_mul16]
    refine arith_wp_mag_add_reads hMagAdd (MagReads.of_magAt (by framecalc using hm3))
      (MagReads.of_magAt (by framecalc using hm3)) (by framecalc using hm3)
      fun vrad m4 hleRad hm4 => ?_
    obtain ⟨vres, hrel, hm4p⟩ := arbAt_pack_auto (by framecalc using hm4 :
      (ArfAt st1 res vr ⋆ MagAt (res + 24#64) vrad ⋆ _) m4)
    have hm4r := arbBinRest_join_arf (vx := .ball bx) (vy := .ball by_) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (by framecalc using hm4p :
        (ArfBinRest st1 res x y (.finite bx.mid) (.finite by_.mid) ⋆
          MagBinRest (res + 24#64) (x + 24#64) (y + 24#64) (some bx.rad) (some by_.rad) ⋆ _) m4)
    refine wp_arb_normalize_fin hFin hIndet hwf1 (by framecalc using hm4r) fun m5 hm5 => ?_
    have hm5s1 := arith_magAt_to_slot_sep (by framecalc using hm5 : (MagAt scrPtr _ ⋆ _) m5)
    have hm5s2 :=
      arith_magAt_to_slot_sep (by framecalc using hm5s1 : (MagAt (scrPtr + 16#64) _ ⋆ _) m5)
    have hm5R := arith_collapse_mag2 (p := scrPtr)
      (by framecalc using hm5s2 : (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ _) m5)
    wp_unfold; exact hJ m5 ⟨vres, fun rx ry hx hy =>
      arb_sub_ball_sound hcov' hleRxy hleRad hrel hx hy, by framecalc using hm5R⟩
  · intro h0 hm3; subst h0; dsimp only
    refine wp_join0 (fun m4 => (ArbSlot res ⋆
        ArbCtxPtrs ctx poolPtr st1 (scrPtr + 32#64) (scrCap - 32) ⋆ region scrPtr 32 ⋆
        ArbBinRest st1 res x y (.ball bx) (.ball by_) ⋆ R) m4)
      (fun _ m4 hm4 => by
        dsimp only [Blocks.get_here]; wp_unfold
        exact hRestore 0#64 .indet m4 (Or.inl rfl) (fun h => absurd h (by decide))
          (by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hm4)) ?_
    intro _ hJ
    fbranch h0' _h; · exact absurd rfl h0'
    have hm3s := arb_slot_pack
      (by framecalc using hm3 : (ArfSlot res ⋆ MagSlot (res + 24#64) ⋆ _) m3)
    have hm3r := arbBinRest_join_arf (vx := .ball bx) (vy := .ball by_) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (by framecalc using hm3s :
        (ArfBinRest st1 res x y (.finite bx.mid) (.finite by_.mid) ⋆
          MagBinRest (res + 24#64) (x + 24#64) (y + 24#64) (some bx.rad) (some by_.rad) ⋆ _) m3)
    have hm3m :=
      arith_magAt_to_slot_sep (by framecalc using hm3r : (MagAt (scrPtr + 16#64) _ ⋆ _) m3)
    have hm3R := arith_collapse_mag2 (p := scrPtr)
      (by framecalc using hm3m : (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ _) m3)
    wp_unfold; exact hJ m3 (by framecalc using hm3R)

/-! ## 2. `arb_mul_wp`, `arb_sqr_wp`, & `arb_mul_si_wp` (`26`–`28`) -/

theorem arb_mul_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hIsZero : Γ.Has "arb_is_zero" arbIsZeroFullSpec)
    (hZero : Γ.Has "arb_zero" arbZeroSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagMul : Γ.Has "mag_mul" magMulSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hArfMul : Γ.Has "arf_mul_err" arfMulErrOomSpec) :
    ∀ xs m Q X, arbMulFullSpec xs m Q X → Func.wp Γ arb_mul.body xs m Q X := by
  rintro ⟨ctx, res, x, y, prec, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, vy, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_mul, arb_mul_body]
  obtain ⟨hrx, hry, hmSlot0⟩ :=
    arbBinPre_extract (by framecalc using hm : (ArbBinPre st res x y vx vy ⋆ _) m)
  refine wp_join0_same (vx = .indet ∨ vy = .indet) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbBinRest st res x y vx vy ⋆ R,
      hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
          rfl (fun _ _ _ _ _ => trivial) (fun _ h => absurd h (by decide)) (by framecalc using hm1)⟩
  intro _ hJind
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hxf _h
  · wp_unfold
    exact hJind (Or.inl (by
      cases vx with | indet => rfl | ball _ => simp [ArbVal.isFinite] at hxf))
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vy, hwf, hry, ?_⟩; dsimp only
  fbranch hyf _h
  · wp_unfold
    exact hJind (Or.inr (by
      cases vy with | indet => rfl | ball _ => simp [ArbVal.isFinite] at hyf))
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl (by assumption)
  obtain ⟨by_, rfl⟩ : ∃ by_, vy = .ball by_ := by
    cases vy with | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl (by assumption)
  refine wp_join0_same ((bx.mid = 0 ∧ bx.rad = 0) ∨ (by_.mid = 0 ∧ by_.rad = 0)) ?_ ?_
  · intro _ hzr; dsimp only [Blocks.get_here]
    refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbBinRest st res x y _ _ ⋆ R,
      hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold
        refine (hQ 1#64 st (.ball (RatBall.point 0)) m1 (Or.inr rfl) hwf
          (PoolState.Extends.refl st)).1 rfl (fun rx ry hx hy _ => ?_)
          (fun h => absurd h (by decide)) (by framecalc using hm1)
        dsimp only; rcases hzr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [ArbVal.isZero_eq_zero rfl h1 h2 hx, CReal.zero_mul]; exact CReal.inBall_point 0
        · rw [ArbVal.isZero_eq_zero rfl h1 h2 hy, CReal.mul_zero]; exact CReal.inBall_point 0⟩
  intro _ hJz
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .ball bx, hwf, hrx, fun rc h01 h1iff => ?_⟩; dsimp only
  fbranch hx1 _h
  · obtain ⟨b, hb, h1, h2⟩ := h1iff.mp (h01.resolve_left hx1); cases hb; wp_unfold
    exact hJz (Or.inl ⟨h1, h2⟩)
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .ball by_, hwf, hry, fun rc h01 h1iff => ?_⟩; dsimp only
  fbranch hy1 _h
  · obtain ⟨b, hb, h1, h2⟩ := h1iff.mp (h01.resolve_left hy1); cases hb; wp_unfold
    exact hJz (Or.inr ⟨h1, h2⟩)
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine arb_ctx_alloc_one_wp hAlloc (sz := 96) (by decide) (by decide) (by decide)
    (by framecalc using hm)
    (fun mF hmF => by
      fbranch _h hne; rotate_left; · exact absurd rfl hne
      have hmS := (arbBinPre_extract
        (by framecalc using hmF : (ArbBinPre st res x y _ _ ⋆ _) mF)).2.2
      wp_unfold; exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf (PoolState.Extends.refl st)).2
        rfl (by framecalc using hmS))
    fun m1 _ _ _ h96Le hscrNz hm1 => ?_
  fbranch h0 _h; · exact absurd h0 hscrNz
  have hm1M := arith_carve_mag6 (by framecalc using hm1 : (region scrPtr 96 ⋆ _) m1)
  obtain ⟨hrx1, hry1, _⟩ :=
    arbBinPre_extract (by framecalc using hm1M : (ArbBinPre st res x y _ _ ⋆ _) m1)
  obtain ⟨_, _, ⟨rfl, rfl⟩, hrfx, hrmx⟩ := hrx1
  obtain ⟨_, _, ⟨rfl, rfl⟩, hrfy, hrmy⟩ := hry1
  obtain ⟨hcap2, hpos2, hfit2, hm1U⟩ := arbCtxPtrs_unpack
    (by framecalc using hm1M : (ArbCtxPtrs ctx poolPtr st (scrPtr + 96#64) (scrCap - 96) ⋆ _) m1)
  wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm1U), ?_⟩
  refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, _, hwf, hrfx, by framecalc using hm1U, fun vax m2 hax _ hm2 => ?_⟩
  dsimp only; wp_unfold; simp only [bv64_sext1_mul16]
  refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm2), ?_⟩
  obtain ⟨hrx2, hry2, _⟩ :=
    arbBinPre_extract (by framecalc using hm2 : (ArbBinPre st res x y _ _ ⋆ _) m2)
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, hrmx2⟩ := hrx2
  obtain ⟨_, _, ⟨rfl, rfl⟩, hrfy2, hrmy2⟩ := hry2
  refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite by_.mid, _, hwf, hrfy2, by framecalc using hm2, fun vay m3 hay _ hm3 => ?_⟩
  dsimp only; wp_unfold; simp only [bv64_sext2_mul16]
  obtain ⟨hrx3, hry3, _⟩ :=
    arbBinPre_extract (by framecalc using hm3 : (ArbBinPre st res x y _ _ ⋆ _) m3)
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, hrmx3⟩ := hrx3
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, hrmy3⟩ := hry3
  refine arith_wp_mag_mul_reads hMagMul (MagReads.of_magAt (by framecalc using hm3)) hrmy3
    (by framecalc using hm3) fun vt1 m4 ht1 hm4 => ?_
  wp_unfold; simp only [bv64_sext1_mul16, bv64_sext3_mul16]
  obtain ⟨hrx4, hry4, _⟩ :=
    arbBinPre_extract (by framecalc using hm4 : (ArbBinPre st res x y _ _ ⋆ _) m4)
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, hrmx4⟩ := hrx4
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, hrmy4⟩ := hry4
  refine arith_wp_mag_mul_reads hMagMul (MagReads.of_magAt (by framecalc using hm4)) hrmx4
    (by framecalc using hm4) fun vt2 m5 ht2 hm5 => ?_
  wp_unfold; simp only [bv64_sext4_mul16]
  obtain ⟨hrx5, hry5, _⟩ :=
    arbBinPre_extract (by framecalc using hm5 : (ArbBinPre st res x y _ _ ⋆ _) m5)
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, hrmx5⟩ := hrx5
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, hrmy5⟩ := hry5
  refine arith_wp_mag_mul_reads hMagMul hrmx5 hrmy5 (by framecalc using hm5) fun vt3 m6 ht3 hm6 =>
    ?_
  wp_unfold; simp only [bv64_sext2_mul16, bv64_sext3_mul16]
  refine arith_wp_mag_add_reads hMagAdd (MagReads.of_magAt (by framecalc using hm6))
    (MagReads.of_magAt (by framecalc using hm6))
    (arith_magAt_to_slot_sep (by framecalc using hm6 : (MagAt (scrPtr + 32#64) vt1 ⋆ _) m6))
    fun vs12 m7 hs12 hm7 => ?_
  wp_unfold; simp only [bv64_sext2_mul16, bv64_sext4_mul16]
  refine arith_wp_mag_add_reads hMagAdd (MagReads.of_magAt (by framecalc using hm7))
    (MagReads.of_magAt (by framecalc using hm7))
    (arith_magAt_to_slot_sep (by framecalc using hm7 : (MagAt (scrPtr + 32#64) vs12 ⋆ _) m7))
    fun vs123 m8 hs123 hm8 => ?_
  wp_unfold; simp only [bv64_sext5_mul16]
  have hm8C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm8 :
    (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 96#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 96)) ⋆ BiPool.At poolPtr st ⋆
      region (scrPtr + 96#64) (scrCap - 96) ⋆
      (MagAt scrPtr vax ⋆ MagAt (scrPtr + 16#64) vay ⋆ MagAt (scrPtr + 32#64) vs123 ⋆
        MagAt (scrPtr + 48#64) vt2 ⋆ MagAt (scrPtr + 64#64) vt3 ⋆ MagSlot (scrPtr + 80#64) ⋆
        ArbBinPre st res x y (.ball bx) (.ball by_) ⋆ R)) m8)
  obtain ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hm8Sp⟩ :=
    arbBinPre_split_arf (by framecalc using hm8C : (ArbBinPre st res x y _ _ ⋆ _) m8)
  refine wp_call_spec hArfMul ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 96#64, st, scrCap - 96, .finite bx.mid, .finite by_.mid, _,
    hwf, by framecalc using hm8Sp, fun ok st1 vr verr m9 h01 hwf1 hExt1 => ?_⟩
  have hcollapse6 : ∀ {P : Mem 64 → Prop} {m' : Mem 64},
      (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆
        MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆ MagSlot (scrPtr + 80#64) ⋆ P) m' →
      (region scrPtr 96 ⋆ P) m' := fun {P} {m'} hm' =>
    arith_collapse_mag6 (p := scrPtr) (by framecalc using hm' :
      (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆
        MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆ MagSlot (scrPtr + 80#64) ⋆ _) m')
  have hRestore : ∀ (ok' : BitVec 64) (vres : ArbVal) (m10 : Mem 64),
      (ok' = 0#64 ∨ ok' = 1#64) →
      (ok' = 1#64 → ∀ rx ry, CReal.inBall rx bx → CReal.inBall ry by_ → vres.contains (rx * ry)) →
      ((if ok' = 1#64 then ArbAt st1 res vres else ArbSlot res) ⋆
        ArbCtxPtrs ctx poolPtr st1 (scrPtr + 96#64) (scrCap - 96) ⋆ region scrPtr 96 ⋆
        ArbBinRest st1 res x y (.ball bx) (.ball by_) ⋆ R) m10 →
      storeOk m10 i64 (ctx + 8#64) ∧
      storeOk (storeMem m10 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
      Q (ok', ()) (storeMem (storeMem m10 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := fun ok' vres m10 hok' hinc hm10 => by
    obtain ⟨hok1, hok2, hctxF⟩ :=
      arbCtxPtrs_restore_after_sub (sz := 96) hcap58 hscrPos hscrFit h96Le
        (by framecalc using hm10 :
        (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 96#64) (scrCap - 96) ⋆ region scrPtr 96 ⋆
          ((if ok' = 1#64 then ArbAt st1 res vres else ArbSlot res) ⋆
            ArbBinRest st1 res x y (.ball bx) (.ball by_) ⋆ R)) m10)
    refine ⟨hok1, hok2, ?_⟩
    rcases hok' with rfl | rfl
    · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hctxF
      exact (hQ 0#64 st1 .indet _ (Or.inl rfl) hwf1 hExt1).2 rfl (by framecalc using hctxF)
    · simp only [↓reduceIte] at hctxF
      exact (hQ 1#64 st1 vres _ (Or.inr rfl) hwf1 hExt1).1 rfl
        (fun rx ry hx hy _ => hinc rfl rx ry hx hy) (fun h => absurd h (by decide))
        (by framecalc using hctxF)
  constructor
  · intro h1 hcov hm9; subst h1; dsimp only
    refine wp_join0 (fun m10 => ∃ vres : ArbVal,
        (∀ rx ry, CReal.inBall rx bx → CReal.inBall ry by_ → vres.contains (rx * ry)) ∧
        (ArbAt st1 res vres ⋆ ArbCtxPtrs ctx poolPtr st1 (scrPtr + 96#64) (scrCap - 96) ⋆
          region scrPtr 96 ⋆ ArbBinRest st1 res x y (.ball bx) (.ball by_) ⋆ R) m10)
      (fun _ m10 ⟨vres, hinc, hm10⟩ => by
        dsimp only [Blocks.get_here]; wp_unfold
        exact hRestore 1#64 vres m10 (Or.inr rfl) (fun _ => hinc)
          (by simp only [↓reduceIte]; exact hm10)) ?_
    intro _ hJ
    fbranch _h hne; rotate_left; · exact absurd hne (by decide)
    have hcov' := hcov bx.mid by_.mid rfl rfl trivial
    wp_unfold; simp only [bv64_sext2_mul16, bv64_sext5_mul16]
    refine arith_wp_mag_add_reads hMagAdd (MagReads.of_magAt (by framecalc using hm9))
      (MagReads.of_magAt (by framecalc using hm9)) (by framecalc using hm9)
      fun vrad m10 hleRad hm10 => ?_
    obtain ⟨vres, hrel, hm10p⟩ := arbAt_pack_auto (by framecalc using hm10 :
      (ArfAt st1 res vr ⋆ MagAt (res + 24#64) vrad ⋆ _) m10)
    have hm10r := arbBinRest_join_arf (vx := .ball bx) (vy := .ball by_) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (by framecalc using hm10p :
        (ArfBinRest st1 res x y (.finite bx.mid) (.finite by_.mid) ⋆
          MagBinRest (res + 24#64) (x + 24#64) (y + 24#64) (some bx.rad) (some by_.rad) ⋆ _) m10)
    refine wp_arb_normalize_fin hFin hIndet hwf1 (by framecalc using hm10r) fun m11 hm11 => ?_
    have hm11s := arith_magAt_to_slot_sep (by framecalc using hm11 : (MagAt scrPtr _ ⋆ _) m11)
    have hm11s :=
      arith_magAt_to_slot_sep (by framecalc using hm11s : (MagAt (scrPtr + 16#64) _ ⋆ _) m11)
    have hm11s :=
      arith_magAt_to_slot_sep (by framecalc using hm11s : (MagAt (scrPtr + 32#64) _ ⋆ _) m11)
    have hm11s :=
      arith_magAt_to_slot_sep (by framecalc using hm11s : (MagAt (scrPtr + 48#64) _ ⋆ _) m11)
    have hm11s :=
      arith_magAt_to_slot_sep (by framecalc using hm11s : (MagAt (scrPtr + 64#64) _ ⋆ _) m11)
    have hm11s :=
      arith_magAt_to_slot_sep (by framecalc using hm11s : (MagAt (scrPtr + 80#64) _ ⋆ _) m11)
    have hm11R := hcollapse6 (m' := m11) (by framecalc using hm11s)
    wp_unfold; exact hJ m11 ⟨vres, fun rx ry hx hy =>
      arb_mul_ball_sound hax hay ht1 ht2 ht3 hs12 hs123 hcov' hleRad hrel hx hy,
      by framecalc using hm11R⟩
  · intro h0 hm9; subst h0; dsimp only
    refine wp_join0 (fun m10 => (ArbSlot res ⋆
        ArbCtxPtrs ctx poolPtr st1 (scrPtr + 96#64) (scrCap - 96) ⋆ region scrPtr 96 ⋆
        ArbBinRest st1 res x y (.ball bx) (.ball by_) ⋆ R) m10)
      (fun _ m10 hm10 => by
        dsimp only [Blocks.get_here]; wp_unfold
        exact hRestore 0#64 .indet m10 (Or.inl rfl) (fun h => absurd h (by decide))
          (by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hm10)) ?_
    intro _ hJ
    fbranch h0' _h; · exact absurd rfl h0'
    have hm9s := arb_slot_pack
      (by framecalc using hm9 : (ArfSlot res ⋆ MagSlot (res + 24#64) ⋆ _) m9)
    have hm9r := arbBinRest_join_arf (vx := .ball bx) (vy := .ball by_) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (by framecalc using hm9s :
        (ArfBinRest st1 res x y (.finite bx.mid) (.finite by_.mid) ⋆
          MagBinRest (res + 24#64) (x + 24#64) (y + 24#64) (some bx.rad) (some by_.rad) ⋆ _) m9)
    have hm9m := arith_magAt_to_slot_sep (by framecalc using hm9r : (MagAt scrPtr _ ⋆ _) m9)
    have hm9m :=
      arith_magAt_to_slot_sep (by framecalc using hm9m : (MagAt (scrPtr + 16#64) _ ⋆ _) m9)
    have hm9m :=
      arith_magAt_to_slot_sep (by framecalc using hm9m : (MagAt (scrPtr + 32#64) _ ⋆ _) m9)
    have hm9m :=
      arith_magAt_to_slot_sep (by framecalc using hm9m : (MagAt (scrPtr + 48#64) _ ⋆ _) m9)
    have hm9m :=
      arith_magAt_to_slot_sep (by framecalc using hm9m : (MagAt (scrPtr + 64#64) _ ⋆ _) m9)
    have hm9R := hcollapse6 (m' := m9) (by framecalc using hm9m)
    wp_unfold; exact hJ m9 (by framecalc using hm9R)

theorem arb_sqr_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hIsZero : Γ.Has "arb_is_zero" arbIsZeroFullSpec)
    (hZero : Γ.Has "arb_zero" arbZeroSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hCz : Γ.Has "arb_contains_zero" arbContainsZeroFullSpec)
    (hMul : Γ.Has "arb_mul" arbMulFullSpec)
    (hSgn : Γ.Has "arf_sgn" arfSgnReadsSpec)
    (hCmpAbs : Γ.Has "arf_cmp_abs_mag" arfCmpAbsMagReadsSpec)
    (hMagMul : Γ.Has "mag_mul" magMulSpec)
    (hMagMul2 : Γ.Has "mag_mul_2exp_si" magMul2ExpSiSpec)
    (hMagFin : Γ.Has "mag_is_finite" magIsFiniteSpec)
    (hFromI64 : Γ.Has "bi_from_i64" biFromI64OomSpec)
    (hMagSet : Γ.Has "mag_set" magSetSpec) :
    ∀ xs m Q X, arbSqrFullSpec xs m Q X → Func.wp Γ arb_sqr.body xs m Q X := by
  rintro ⟨ctx, res, x, prec, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_sqr, arb_sqr_body]
  obtain ⟨hrx, hmSlot0⟩ :=
    arbUnaryPre_extract (by framecalc using hm : (ArbUnaryPre st res x vx ⋆ _) m)
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hnf hf
  · refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbUnaryRest st res x vx ⋆ R,
      hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
          rfl (fun _ _ => trivial) (fun _ h => by cases h) (by framecalc using hm1)⟩
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl (by assumption)
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .ball bx, hwf, hrx, fun rc h01 h1iff => ?_⟩; dsimp only
  fbranch hz1 _h
  · obtain ⟨b, hb, h1, h2⟩ := h1iff.mp (h01.resolve_left hz1); cases hb
    refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbUnaryRest st res x _ ⋆ R,
      hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold
        refine (hQ 1#64 st (.ball (RatBall.point 0)) m1 (Or.inr rfl) hwf
          (PoolState.Extends.refl st)).1 rfl (fun r hr => ?_) (fun b hb => by
            cases hb; exact Rat.le_refl)
          (by framecalc using hm1)
        rw [ArbVal.isZero_eq_zero rfl h1 h2 hr, CReal.zero_mul]; exact CReal.inBall_point 0⟩
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine arb_ctx_alloc_one_wp hAlloc (sz := 32) (by decide) (by decide) (by decide)
    (by framecalc using hm)
    (fun mF hmF => by
      fbranch _h hne; rotate_left; · exact absurd rfl hne
      have hmS := (arbUnaryPre_extract (by framecalc using hmF : (ArbUnaryPre st res x _ ⋆ _) mF)).2
      wp_unfold; exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf (PoolState.Extends.refl st)).2
        rfl (by framecalc using hmS))
    fun m1 _ _ _ h32Le hscrNz hm1 => ?_
  fbranch h0 _h; · exact absurd h0 hscrNz
  have hm1M := arith_carve_mag2 (by framecalc using hm1 : (region scrPtr 32 ⋆ _) m1)
  obtain ⟨hrx1, _⟩ := arbUnaryPre_extract
    (by framecalc using hm1M : (ArbUnaryPre st res x _ ⋆ _) m1)
  obtain ⟨_, _, ⟨rfl, rfl⟩, hrfx1, hrmx1⟩ := hrx1
  obtain ⟨hcap2, hpos2, hfit2, hm1U⟩ := arbCtxPtrs_unpack
    (by framecalc using hm1M : (ArbCtxPtrs ctx poolPtr st (scrPtr + 32#64) (scrCap - 32) ⋆ _) m1)
  wp_unfold; simp only [bv64_sext1_mul16]
  refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm1U), ?_⟩
  refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, _, hwf, hrfx1, by framecalc using hm1U, fun vax m2 hax _ hm2 => ?_⟩
  dsimp only; wp_unfold
  obtain ⟨hrx2, _⟩ := arbUnaryPre_extract (by framecalc using hm2 : (ArbUnaryPre st res x _ ⋆ _) m2)
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, hrmx2⟩ := hrx2
  refine arith_wp_mag_add_reads hMagAdd (MagReads.of_magAt (by framecalc using hm2)) hrmx2
    (arith_magAt_to_slot_sep (by framecalc using hm2 : (MagAt scrPtr vax ⋆ _) m2))
    fun vb m3 hleB hm3 => ?_
  have hvbGe : magLe (some (bx.mid.abs + bx.rad)) vb := magLe_add_trans hax hleB
  -- After fast path (`arb_contains_zero == 0`), join to fallback with `(ok, st1, ArbSlot res)`
  fjoin_vars (inv := fun ok m4 => ∃ st1 : PoolState, st1.Wf ∧ st.Extends st1 ∧
      (ok = 0#64 ∨ ok = 1#64) ∧
      (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 32#64) (scrCap - 32) ⋆
        MagAt scrPtr vb ⋆ MagSlot (scrPtr + 16#64) ⋆
        ArbSlot res ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R) m4); rotate_left
  · obtain ⟨hrx3, hm3S⟩ := arbUnaryPre_extract
      (by framecalc using hm3 : (ArbUnaryPre st res x _ ⋆ _) m3)
    wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm3), ?_⟩
    refine wp_call_spec hCz ?_; dsimp only [vals, Arg.val]
    refine ⟨st, .ball bx, _, hwf, hrx3, by framecalc using hm3, fun cz _ _ => ?_⟩; dsimp only
    fbranch hcz0 _hcz1
    · have hm3C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm3 :
        (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 32#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 32)) ⋆ BiPool.At poolPtr st ⋆
          region (scrPtr + 32#64) (scrCap - 32) ⋆
          (MagAt scrPtr vb ⋆ MagSlot (scrPtr + 16#64) ⋆ ArbUnaryPre st res x (.ball bx) ⋆ R)) m3)
      have hm3B := arbUnaryPre_to_binPre_self
        (by framecalc using hm3C : (ArbUnaryPre st res x _ ⋆ _) m3)
      refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 32#64, st, scrCap - 32, .ball bx, .ball bx, _,
        hwf, by framecalc using hm3B, fun ok st1 vres m4 h01 hwf1 hExt1 => ?_⟩
      constructor
      · intro h1 hmul _ hm4; subst h1; dsimp only
        rw [arbBinRest_self_eq_unaryRest] at hm4
        have hfall4 : ∀ m', (ArbAt st1 res vres ⋆ ArbCtxPtrs ctx poolPtr st1 (scrPtr + 32#64)
            (scrCap - 32) ⋆ MagAt scrPtr vb ⋆ MagSlot (scrPtr + 16#64) ⋆
            ArbUnaryRest st1 res x (.ball bx) ⋆ R) m' →
            J (1#64, ()) m' := fun m' hm' => by
          have hs := arith_arbAt_to_slot_sep (by framecalc using hm' : (ArbAt st1 res _ ⋆ _) m')
          exact hJ 1#64 m' ⟨st1, hwf1, hExt1, Or.inr rfl, by framecalc using hs⟩
        fbranch _h1 h0'; rotate_left; · exact absurd h0' (by decide)
        refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, vres, hwf1, ArbReads.of_arbAt (by framecalc using hm4), ?_⟩; dsimp only
        fbranch hfin hnf1; rotate_left; · wp_unfold; exact hfall4 m4 (by framecalc using hm4)
        obtain ⟨br, rfl⟩ : ∃ br, vres = .ball br := by
          cases vres with | ball b => exact ⟨b, rfl⟩ | indet => simp [ArbVal.isFinite] at hfin
        obtain ⟨_, _, _, hm4U⟩ := arbCtxPtrs_unpack
          (by framecalc using hm4 : (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 32#64) (scrCap - 32) ⋆
            _) m4)
        obtain ⟨_, _, ⟨rfl, rfl⟩, hrfr, hrmr⟩ :=
          ArbReads.of_arbAt (by framecalc using hm4 : (ArbAt st1 res (.ball br) ⋆ _) m4)
        wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm4U), ?_⟩
        refine wp_call_spec hSgn ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, .finite br.mid, _, hwf1, hrfr, by framecalc using hm4U, ?_⟩; dsimp only
        fbranch hsGe hsLt; rotate_left; · wp_unfold; exact hfall4 m4 (by framecalc using hm4)
        have hmidNn : 0 ≤ br.mid := arf_sgn_gt_lt_iff.2.mp hsGe
        wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm4U), ?_⟩
        refine wp_call_spec hCmpAbs ?_; dsimp only [vals, Arg.val]
        refine ⟨st1, .finite br.mid, some br.rad, _, hwf1, hrfr, hrmr, by framecalc using hm4U,
          fun cmp hcmp => ?_⟩; dsimp only
        have hgeIff := (arf_cmp_abs_mag_ge_zero_iff (hcmp br.mid br.rad rfl rfl)).1
        fbranch hcGe hcLt; rotate_left; · wp_unfold; exact hfall4 m4 (by framecalc using hm4)
        have hradLe : br.rad ≤ br.mid := by
          have := hgeIff.mp hcGe; rwa [Rat.abs_of_nonneg hmidNn] at this
        have hm4s := arith_magAt_to_slot_sep (by framecalc using hm4 : (MagAt scrPtr vb ⋆ _) m4)
        have hm4R := arith_collapse_mag2 (p := scrPtr)
          (by framecalc using hm4s : (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ _) m4)
        obtain ⟨hok1, hok2, hctxF⟩ :=
          arbCtxPtrs_restore_after_sub (sz := 32) hcap58 hscrPos hscrFit h32Le
            (by framecalc using hm4R :
            (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 32#64) (scrCap - 32) ⋆ region scrPtr 32 ⋆
              (ArbAt st1 res (.ball br) ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R)) m4)
        wp_unfold; exact ⟨hok1, hok2, (hQ 1#64 st1 (.ball br) _ (Or.inr rfl) hwf1 hExt1).1 rfl
          (fun r hr => hmul r r hr hr trivial) (fun b hb => by cases hb; exact hradLe)
          (by framecalc using hctxF)⟩
      · intro h0 hm4; subst h0; dsimp only
        rw [arbBinRest_self_eq_unaryRest] at hm4
        fbranch hne _h0; · exact absurd rfl hne
        wp_unfold; exact hJ 0#64 m4 ⟨st1, hwf1, hExt1, Or.inl rfl, by framecalc using hm4⟩
    · have hm3C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm3S :
        (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 32#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 32)) ⋆ BiPool.At poolPtr st ⋆
          region (scrPtr + 32#64) (scrCap - 32) ⋆
          (MagAt scrPtr vb ⋆ MagSlot (scrPtr + 16#64) ⋆ ArbSlot res ⋆
            ArbUnaryRest st res x (.ball bx) ⋆ R)) m3)
      wp_unfold; exact hJ 1#64 m3 ⟨st, hwf, PoolState.Extends.refl st, Or.inr rfl,
        by framecalc using hm3C⟩
  rintro ⟨st1, hwf1, hExt1, hok01, hm4⟩
  refine wp_join_vars1 (fun (okF : BitVec 64) mF => ∃ (stF : PoolState) (vres : ArbVal),
      stF.Wf ∧ st1.Extends stF ∧ (okF = 0#64 ∨ okF = 1#64) ∧
      (okF = 1#64 → (∀ r, CReal.inBall r bx → vres.contains (r * r)) ∧
        (∀ b : RatBall, vres = .ball b → b.rad ≤ b.mid)) ∧
      ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 32#64) (scrCap - 32) ⋆ region scrPtr 32 ⋆
        ArbUnaryRest stF res x (.ball bx) ⋆ R) mF)
    (fun _ okF mF ⟨stF, vres, hwfF, hExtF, hokF01, hsound, hmF⟩ => by
      dsimp only [Blocks.get_here]
      obtain ⟨hok1, hok2, hctxF⟩ :=
        arbCtxPtrs_restore_after_sub (sz := 32) hcap58 hscrPos hscrFit h32Le
          (by framecalc using hmF :
          (ArbCtxPtrs ctx poolPtr stF (scrPtr + 32#64) (scrCap - 32) ⋆ region scrPtr 32 ⋆
            ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
              ArbUnaryRest stF res x (.ball bx) ⋆ R)) mF)
      have hExtAll := PoolState.Extends.trans hExt1 hExtF
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      rcases hokF01 with rfl | rfl
      · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hctxF
        exact (hQ 0#64 stF .indet _ (Or.inl rfl) hwfF hExtAll).2 rfl (by framecalc using hctxF)
      · simp only [↓reduceIte] at hctxF
        exact (hQ 1#64 stF vres _ (Or.inr rfl) hwfF hExtAll).1 rfl
          (hsound rfl).1 (hsound rfl).2 (by framecalc using hctxF)) ?_
  intro _ hJf
  have hcol2 : ∀ {P : Mem 64 → Prop} {m' : Mem 64},
      (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ P) m' → (region scrPtr 32 ⋆ P) m' :=
        fun {P} {m'} hm' =>
    arith_collapse_mag2 (p := scrPtr)
      (by framecalc using hm' : (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ _) m')
  fbranch hokNz hok0
  · have hok1 : ok = 1#64 := hok01.resolve_left hokNz
    subst hok1
    refine arith_wp_mag_mul_reads hMagMul (MagReads.of_magAt (by framecalc using hm4))
      (MagReads.of_magAt (by framecalc using hm4)) (by framecalc using hm4)
      fun vbsq m5 hleBsq hm5 => ?_
    obtain ⟨m5m, m5e, hwf5, hval5, hld50, hld51⟩ :=
      MagReads.load_pair (MagReads.of_magAt
        (by framecalc using hm5 : (MagAt (scrPtr + 16#64) vbsq ⋆ _) m5))
    wp_unfold; refine wp_call_spec hMagMul2 ?_; dsimp only [vals, Arg.val]
    refine ⟨m5m, m5e, _, hld50, hld51, hwf5,
      arith_magAt_to_slot_sep (by framecalc using hm5 : (MagAt (scrPtr + 16#64) vbsq ⋆ _) m5),
      fun vb2 m6 hleB2 hm6 => ?_⟩
    dsimp only; rw [hval5] at hleB2
    refine wp_group_fwd_i64 hJf fun _ hJf => ?_
    refine wp_call_spec hMagFin ?_; dsimp only [vals, Arg.val]
    refine ⟨vb2, _, by framecalc using hm6, ?_⟩; dsimp only
    fbranch hmf0 hmfNz
    · refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, _, hwf1, by framecalc using hm6, fun m7 hm7 => by
        dsimp only; wp_unfold
        have hm7s := arith_magAt_to_slot_sep (by framecalc using hm7 : (MagAt scrPtr _ ⋆ _) m7)
        have hm7s :=
          arith_magAt_to_slot_sep (by framecalc using hm7s : (MagAt (scrPtr + 16#64) _ ⋆ _) m7)
        have hm7R := hcol2 (m' := m7) (by framecalc using hm7s)
        exact hJf 1#64 m7 ⟨st1, .indet, hwf1, PoolState.Extends.refl st1, Or.inr rfl,
          fun _ => ⟨fun _ _ => trivial, fun _ h => by cases h⟩,
          by simp only [↓reduceIte]; framecalc using hm7R⟩⟩
    obtain ⟨qb2, rfl⟩ : ∃ q, vb2 = some q := by
      cases vb2 with | none => simp at hmfNz | some q => exact ⟨q, rfl⟩
    have hqb2nn : 0 ≤ qb2 := arith_magWord_val_nonneg_opt
      (by framecalc using hm6 : (MagAt (scrPtr + 16#64) (some qb2) ⋆ _) m6) qb2 rfl
    have hqb_chain : ∃ qb qbsq : Rat,
        bx.mid.abs + bx.rad ≤ qb ∧ qb * qb ≤ qbsq ∧ qbsq * dyadicVal 1 (-1) ≤ qb2 := by
      cases vbsq with
      | none => simp [magMul2ExpOpt, magLe] at hleB2
      | some qbsq =>
        cases vb with
        | none => simp [magMulOpt, magLe] at hleBsq
        | some qb =>
          simp only [magLe, magMulOpt, magMul2ExpOpt] at hvbGe hleBsq hleB2
          have hmul1 : qbsq * dyadicVal 1 (-1) ≤ qb2 := by
            by_cases h0 : qbsq = 0
            · rw [h0, Rat.zero_mul]; exact hqb2nn
            · simp only [h0, ↓reduceIte] at hleB2
              have he1 : (BitVec.signExtend 64 (-(1 : BitVec 32))).toInt = -1 := by decide
              simpa [he1] using hleB2
          exact ⟨qb, qbsq, hvbGe, hleBsq, hmul1⟩
    obtain ⟨qb, qbsq, hqb, hqbsq, hqb2le⟩ := hqb_chain
    obtain ⟨b2m, b2e, hwfB2, hvalB2, hm6u⟩ :=
      magAt_unpack (by framecalc using hm6 : (MagAt (scrPtr + 16#64) (some qb2) ⋆ _) m6)
    have hfinB2 : b2m ≠ magInfMan := fun h => by
      have := (magWord_val_is_inf_iff hwfB2).mpr h; rw [hvalB2] at this; cases this
    refine wp_group_fwd_i64 hJf fun _ hJf => ?_
    wp_unfold; refine ⟨b2m, loadVal_cell64 (by framecalc using hm6u), ?_⟩
    fbranch hb2z hb2Nz
    · have hqb2_0 : qb2 = 0 := by
        have hv : MagWord.val 0#64 b2e = some 0 := by unfold MagWord.val magInfMan; simp
        rw [hb2z] at hvalB2; exact Option.some.inj (hvalB2.symm.trans hv)
      refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, _, hwf1, by framecalc using hm6, fun m7 hm7 => by
        dsimp only; wp_unfold
        have hm7s := arith_magAt_to_slot_sep (by framecalc using hm7 : (MagAt scrPtr _ ⋆ _) m7)
        have hm7s :=
          arith_magAt_to_slot_sep (by framecalc using hm7s : (MagAt (scrPtr + 16#64) _ ⋆ _) m7)
        have hm7R := hcol2 (m' := m7) (by framecalc using hm7s)
        refine hJf 1#64 m7 ⟨st1, .ball (RatBall.point 0), hwf1, PoolState.Extends.refl st1,
          Or.inr rfl, fun _ => ⟨fun r hr => ?_, fun b hb => by cases hb; exact Rat.le_refl⟩,
          by simp only [↓reduceIte]; framecalc using hm7R⟩
        unfold ArbVal.contains
        simpa [hqb2_0, RatBall.point] using arb_sqr_fallback_sound hqb hqbsq hqb2le hqb2nn hr⟩
    -- Clamp `b2` if `b2->exp < -ARF_EXP_BOUND + 32`
    refine wp_join0 (fun m7 => ∃ (cm ce : BitVec 64) (qc : Rat),
        MagWord.Wf cm ce ∧ MagWord.val cm ce = some qc ∧ cm ≠ 0#64 ∧ cm ≠ magInfMan ∧
        qb2 ≤ qc ∧ 0 ≤ qc ∧ -arfExpBound + 32 ≤ ce.toInt ∧ ce.toInt ≤ magExpBound ∧
        qc = dyadicVal (cm.toNat : Int) (ce.toInt - 30) ∧
        (cell64 (scrPtr + 16#64) cm ⋆ cell64 (scrPtr + 16#64 + 8#64) ce ⋆
          MagAt scrPtr vb ⋆ ArbSlot res ⋆
            ArbCtxPtrs ctx poolPtr st1 (scrPtr + 32#64) (scrCap - 32) ⋆
          ArbUnaryRest st1 res x (.ball bx) ⋆ R) m7) ?_ ?_; rotate_left
    · intro _ hJc
      let es : BitVec 64 := (0 : BitVec 64) - 288230376151711744 +
        BitVec.signExtend 64 (32 : BitVec 32)
      have heSafe : es.toInt = -arfExpBound + 32 := by dsimp only [es]; unfold arfExpBound; decide
      have heSafeEq : es = BitVec.ofInt 64 (-arfExpBound + 32) := by
        dsimp only [es]; unfold arfExpBound; decide
      wp_unfold; refine ⟨b2e, loadVal_cell64 (by framecalc using hm6u), ?_⟩
      fbranch hlt hge
      · rw [show ((0 : BitVec 64) - 288230376151711744 +
            BitVec.signExtend 64 (32 : BitVec 32)).toInt = -arfExpBound + 32 from heSafe] at hlt
        obtain ⟨hwfC, qc, hvalC, hleC, hnnC, heC, hqcEq⟩ :=
          magWord_clamp_emin_safe hwfB2 hvalB2 hb2Nz hlt
        obtain ⟨hok0, hm6a⟩ := store_cell64 (BitVec.ofNat 64 magLimbMin)
          (by framecalc using hm6u : (cell64 (scrPtr + 16#64) b2m ⋆ _) m6)
        obtain ⟨hok1, hm6b⟩ := store_cell64 es
          (by framecalc using hm6a : (cell64 (scrPtr + 16#64 + 8#64) b2e ⋆ _)
            (storeMem m6 i64 (scrPtr + 16#64) (BitVec.ofNat 64 magLimbMin)))
        refine ⟨hok0, hok1, hJc _ ⟨BitVec.ofNat 64 magLimbMin, es, qc,
          by rw [heSafeEq]; exact hwfC, by rw [heSafeEq]; exact hvalC,
          by unfold magLimbMin; decide, by unfold magLimbMin magInfMan; decide,
          hleC, hnnC, by rw [heSafe]; exact Int.le_refl _,
          by rw [heSafe]; unfold arfExpBound magExpBound; omega,
          by rw [heSafeEq]; exact hqcEq,
          (by framecalc using hm6b :
            (cell64 (scrPtr + 16#64) (BitVec.ofNat 64 magLimbMin) ⋆
              cell64 (scrPtr + 16#64 + 8#64) es ⋆ MagAt scrPtr vb ⋆ ArbSlot res ⋆
              ArbCtxPtrs ctx poolPtr st1 (scrPtr + 32#64) (scrCap - 32) ⋆
              ArbUnaryRest st1 res x (.ball bx) ⋆ R)
            (storeMem (storeMem m6 i64 (scrPtr + 16#64) (BitVec.ofNat 64 magLimbMin)) i64
              (scrPtr + 16#64 + 8#64) es))⟩⟩
      · rw [show ((0 : BitVec 64) - 288230376151711744 +
            BitVec.signExtend 64 (32 : BitVec 32)).toInt = -arfExpBound + 32 from heSafe] at hge
        have hnb := magWord_wf_normal hwfB2 hb2Nz hfinB2
        have hqb2Eq : qb2 = dyadicVal (b2m.toNat : Int) (b2e.toInt - 30) := by
          have hv := magWord_val_normal (exp := b2e) hb2Nz hfinB2; rw [hvalB2] at hv
          exact Option.some.inj hv
        exact hJc m6 ⟨b2m, b2e, qb2, hwfB2, hvalB2, hb2Nz, hfinB2, Rat.le_refl,
          hqb2nn, by omega, hnb.2.2.2, hqb2Eq, by framecalc using hm6u⟩
    intro _ m7 ⟨cm, ce, qc, hwfC, hvalC, hcmNz, hcmFin, hqb2Le, hqcNn, hceLo, hceHi, hqcEq, hm7⟩
    dsimp only [Blocks.get_here]
    obtain ⟨_, _, _, hm7U⟩ := arbCtxPtrs_unpack
      (by framecalc using hm7 : (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 32#64) (scrCap - 32) ⋆ _) m7)
    wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm7U),
      cm, loadVal_cell64 (by framecalc using hm7U), ?_⟩
    refine wp_call_spec hFromI64 ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, _, hwf1, by framecalc using hm7U, fun mh st2 m8 hwf2 hExt2 hmhSpec hm8 => ?_⟩
    dsimp only
    have hm8C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm8 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 32#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 32)) ⋆ BiPool.At poolPtr st2 ⋆
        region (scrPtr + 32#64) (scrCap - 32) ⋆
        (cell64 (scrPtr + 16#64) cm ⋆ cell64 (scrPtr + 16#64 + 8#64) ce ⋆
          MagAt scrPtr vb ⋆ ArbSlot res ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R)) m8)
    have hm8r := arbUnaryRest_mono_sep hExt2
      (by framecalc using hm8C : (ArbUnaryRest st1 res x _ ⋆ _) m8)
    refine wp_group_fwd_i64 hJf fun _ hJf => ?_
    fbranch hmh0 hmhNz
    · have hm8m := magAt_pack hwfC hvalC (by framecalc using hm8r :
        (cell64 (scrPtr + 16#64) cm ⋆ cell64 (scrPtr + 16#64 + 8#64) ce ⋆ _) m8)
      have hm8s := arith_magAt_to_slot_sep (by framecalc using hm8m : (MagAt scrPtr _ ⋆ _) m8)
      have hm8s :=
        arith_magAt_to_slot_sep (by framecalc using hm8s : (MagAt (scrPtr + 16#64) _ ⋆ _) m8)
      have hm8R := hcol2 (m' := m8) (by framecalc using hm8s)
      wp_unfold; exact hJf 0#64 m8 ⟨st2, .indet, hwf2, hExt2, Or.inl rfl,
        fun h => absurd h (by decide),
        by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; framecalc using hm8R⟩
    have hdenMh := hmhSpec.resolve_left hmhNz
    have hnbC := magWord_wf_normal hwfC hcmNz hcmFin
    have hcmI : cm.toInt = (cm.toNat : Int) :=
      bv64_toInt_eq_toNat_of_lt (by unfold magLimbTop at hnbC; omega)
    rw [hcmI] at hdenMh
    have hcmPos : (cm.toNat : Int) ≠ 0 := by unfold magLimbMin at hnbC; omega
    have hsub30 : (ce - 30#64).toInt = ce.toInt - 30 := by
      have h30 : (30#64 : BitVec 64).toInt = 30 := by decide
      rw [bv64_toInt_sub_small
        (by unfold arfExpBound at hceLo; omega)
        (by unfold magExpBound at hceHi; omega), h30]
    have hwfRes : ArfWord.Wf st2 mh (ce - 30#64) 0#64 (.finite qc) :=
      ⟨rfl, (cm.toNat : Int), hdenMh, fun h => absurd h hcmPos,
        by rw [hsub30]; unfold arfExpBound at hceLo ⊢; omega,
        by rw [hsub30]; unfold magExpBound at hceHi; unfold arfExpBound; omega,
        by rw [hsub30, hqcEq]⟩
    have hm8sp := arb_slot_unpack (by framecalc using hm8r : (ArbSlot res ⋆ _) m8)
    obtain ⟨w0, w1, w2, hm8u⟩ := arfSlot_unpack (by framecalc using hm8sp : (ArfSlot res ⋆ _) m8)
    obtain ⟨hok0, hm8a⟩ := store_cell64 mh (by framecalc using hm8u : (cell64 res w0 ⋆ _) m8)
    have hldCe : loadVal (storeMem m8 i64 res mh) i64 (scrPtr + 16#64 + 8#64) = some ce :=
      loadVal_cell64 (by framecalc using hm8a)
    obtain ⟨hok1, hm8b⟩ := store_cell64 (ce - 30#64)
      (by framecalc using hm8a : (cell64 (res + 8#64) w1 ⋆ _) (storeMem m8 i64 res mh))
    obtain ⟨hok2, hm9⟩ := store_cell64 0#64
      (by framecalc using hm8b : (cell64 (res + 16#64) w2 ⋆ _)
        (storeMem (storeMem m8 i64 res mh) i64 (res + 8#64) (ce - 30#64)))
    have hm9a := arfAt_pack hwfRes (by framecalc using hm9 :
      (cell64 res mh ⋆ cell64 (res + 8#64) (ce - 30#64) ⋆ cell64 (res + 16#64) 0#64 ⋆ _)
        (storeMem (storeMem (storeMem m8 i64 res mh) i64 (res + 8#64) (ce - 30#64)) i64
          (res + 16#64) 0#64))
    wp_unfold
    simp only [show BitVec.signExtend 64 (30 : BitVec 32) = 30#64 by decide]
    refine ⟨hok0, ce, hldCe, hok1, hok2, ?_⟩
    refine wp_call_spec hMagSet ?_; dsimp only [vals, Arg.val]
    refine ⟨cm, ce, _, loadVal_cell64 (by framecalc using hm9a),
      loadVal_cell64 (by framecalc using hm9a), hwfC, by framecalc using hm9a, fun m10 hm10 => ?_⟩
    dsimp only; rw [hvalC] at hm10
    have hm10a := arb_at_pack (v := .ball ⟨qc, qc, hqcNn⟩) ⟨rfl, rfl⟩ (by framecalc using hm10 :
      (ArfAt st2 res (.finite qc) ⋆ MagAt (res + 24#64) (some qc) ⋆ _) m10)
    have hm10m := magAt_pack hwfC hvalC (by framecalc using hm10a :
      (cell64 (scrPtr + 16#64) cm ⋆ cell64 (scrPtr + 16#64 + 8#64) ce ⋆ _) m10)
    have hm10s := arith_magAt_to_slot_sep (by framecalc using hm10m : (MagAt scrPtr _ ⋆ _) m10)
    have hm10s :=
      arith_magAt_to_slot_sep (by framecalc using hm10s : (MagAt (scrPtr + 16#64) _ ⋆ _) m10)
    have hm10R := hcol2 (m' := m10) (by framecalc using hm10s)
    wp_unfold; refine hJf 1#64 m10 ⟨st2, .ball ⟨qc, qc, hqcNn⟩, hwf2, hExt2, Or.inr rfl,
      fun _ => ⟨fun r hr => arb_sqr_fallback_sound hqb hqbsq (Rat.le_trans hqb2le hqb2Le) hqcNn hr,
        fun b hb => by cases hb; exact Rat.le_refl⟩,
      by simp only [↓reduceIte]; framecalc using hm10R⟩
  · subst hok0
    have hm4s := arith_magAt_to_slot_sep (by framecalc using hm4 : (MagAt scrPtr _ ⋆ _) m4)
    have hm4R := hcol2 (m' := m4) (by framecalc using hm4s)
    wp_unfold; exact hJf 0#64 m4 ⟨st1, .indet, hwf1, PoolState.Extends.refl st1, Or.inl rfl,
      fun h => absurd h (by decide),
      by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; framecalc using hm4R⟩

theorem arb_mul_si_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hSetSi : Γ.Has "arb_set_si" arbSetSiFullSpec)
    (hMul : Γ.Has "arb_mul" arbMulFullSpec) :
    ∀ xs m Q X, arbMulSiFullSpec xs m Q X → Func.wp Γ arb_mul_si.body xs m Q X := by
  rintro ⟨ctx, res, x, c, prec, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_mul_si, arb_mul_si_body]
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine arb_ctx_alloc_one_wp hAlloc (sz := 40) (by decide) (by decide) (by decide)
    (by framecalc using hm)
    (fun mF hmF => by
      fbranch _h hne; rotate_left; · exact absurd rfl hne
      have hmS := (arbUnaryPre_extract
        (by framecalc using hmF : (ArbUnaryPre st res x vx ⋆ _) mF)).2
      wp_unfold; exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf (PoolState.Extends.refl st)).2
        rfl (by framecalc using hmS))
    fun m1 _ _ _ h40Le hscrNz hm1 => ?_
  fbranch h0 _h; · exact absurd h0 hscrNz
  have hm1S := sep_mono (P' := ArbSlot scrPtr) (fun _ h => arb_region40_to_slot h)
    (by framecalc using hm1 : (region scrPtr 40 ⋆ _) m1)
  obtain ⟨hcap2, hpos2, hfit2, hm1U⟩ := arbCtxPtrs_unpack
    (by framecalc using hm1S : (ArbCtxPtrs ctx poolPtr st (scrPtr + 40#64) (scrCap - 40) ⋆ _) m1)
  wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm1U), ?_⟩
  refine wp_call_spec hSetSi ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, by framecalc using hm1U, fun ok1 st1 m2 h01_1 hwf1 hExt1 => ?_⟩
  constructor
  · intro h1 hm2; subst h1; dsimp only
    fjoin_vars (inv := fun okF mF => ∃ (stF : PoolState) (vres : ArbVal),
        stF.Wf ∧ st1.Extends stF ∧ (okF = 0#64 ∨ okF = 1#64) ∧
        (okF = 1#64 → ∀ r, vx.contains r → vres.contains (r * CReal.ofRat (c.toInt : Rat))) ∧
        ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
          ArbCtxPtrs ctx poolPtr stF (scrPtr + 40#64) (scrCap - 40) ⋆ region scrPtr 40 ⋆
          ArbUnaryRest stF res x vx ⋆ R) mF)
    · rintro ⟨stF, vres, hwfF, hExtF, hokF01, hinc, hmF⟩
      obtain ⟨hok1, hok2, hctxF⟩ :=
        arbCtxPtrs_restore_after_sub (sz := 40) hcap58 hscrPos hscrFit h40Le
          (by framecalc using hmF :
          (ArbCtxPtrs ctx poolPtr stF (scrPtr + 40#64) (scrCap - 40) ⋆ region scrPtr 40 ⋆
            ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
              ArbUnaryRest stF res x vx ⋆ R)) mF)
      have hExtAll := PoolState.Extends.trans hExt1 hExtF
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      rcases hokF01 with rfl | rfl
      · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hctxF
        exact (hQ 0#64 stF .indet _ (Or.inl rfl) hwfF hExtAll).2 rfl (by framecalc using hctxF)
      · simp only [↓reduceIte] at hctxF
        exact (hQ 1#64 stF vres _ (Or.inr rfl) hwfF hExtAll).1 rfl (hinc rfl)
          (by framecalc using hctxF)
    · fbranch _h hne; rotate_left; · exact absurd hne (by decide)
      have hm2C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm2 :
        (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 40#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 40)) ⋆ BiPool.At poolPtr st1 ⋆
          region (scrPtr + 40#64) (scrCap - 40) ⋆
          (ArbAt st1 scrPtr (.ball (RatBall.point (c.toInt : Rat))) ⋆
            ArbUnaryPre st res x vx ⋆ R)) m2)
      have hm2u := arbUnaryPre_mono_sep hExt1
        (by framecalc using hm2C : (ArbUnaryPre st res x vx ⋆ _) m2)
      obtain ⟨hm2B, hBack⟩ := arbUnaryPre_to_binPre_fresh_y (by framecalc using hm2u :
        (ArbUnaryPre st1 res x vx ⋆ ArbAt st1 scrPtr (.ball (RatBall.point (c.toInt : Rat))) ⋆
          _) m2)
      refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 40#64, st1, scrCap - 40, vx, .ball (RatBall.point (c.toInt : Rat)),
        _, hwf1, by framecalc using hm2B, fun ok2 st2 vres m3 _ hwf2 hExt2 => ?_⟩
      constructor
      · intro h1 hmul _ hm3; subst h1; dsimp only
        have hm3b := hBack st2 m3 _ (by framecalc using hm3)
        have hm3R :=
          arith_arbAt_to_region40_sep (by framecalc using hm3b : (ArbAt st2 scrPtr _ ⋆ _) m3)
        wp_unfold; exact hJ 1#64 m3 ⟨st2, vres, hwf2, hExt2, Or.inr rfl,
          fun _ r hr => hmul r (CReal.ofRat (c.toInt : Rat)) hr (CReal.inBall_point _) trivial,
          by simp only [↓reduceIte]; framecalc using hm3R⟩
      · intro h0 hm3; subst h0; dsimp only
        have hm3b := hBack st2 m3 _ (by framecalc using hm3)
        have hm3R :=
          arith_arbAt_to_region40_sep (by framecalc using hm3b : (ArbAt st2 scrPtr _ ⋆ _) m3)
        wp_unfold; exact hJ 0#64 m3 ⟨st2, .indet, hwf2, hExt2, Or.inl rfl,
          fun h => absurd h (by decide),
          by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; framecalc using hm3R⟩
  · intro h0 hm2; subst h0; dsimp only
    fjoin_vars (inv := fun okF mF => okF = 0#64 ∧ mF = m2)
    · rintro ⟨rfl, rfl⟩
      have hm2C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm2 :
        (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 40#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 40)) ⋆ BiPool.At poolPtr st1 ⋆
          region (scrPtr + 40#64) (scrCap - 40) ⋆ (ArbSlot scrPtr ⋆ ArbUnaryPre st res x vx ⋆
            R)) mF)
      have hm2u := arbUnaryPre_mono_sep hExt1
        (by framecalc using hm2C : (ArbUnaryPre st res x vx ⋆ _) mF)
      have hm2s := (arbUnaryPre_extract hm2u).2
      have hm2R := arith_arbSlot_to_region40_sep (by framecalc using hm2s : (ArbSlot scrPtr ⋆ _) mF)
      obtain ⟨hok1, hok2, hctxF⟩ :=
        arbCtxPtrs_restore_after_sub (sz := 40) hcap58 hscrPos hscrFit h40Le
          (by framecalc using hm2R :
          (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 40#64) (scrCap - 40) ⋆ region scrPtr 40 ⋆
            (ArbSlot res ⋆ ArbUnaryRest st1 res x vx ⋆ R)) mF)
      wp_unfold; exact ⟨hok1, hok2, (hQ 0#64 st1 .indet _ (Or.inl rfl) hwf1 hExt1).2 rfl
        (by framecalc using hctxF)⟩
    · fbranch h0' _h; · exact absurd rfl h0'
      wp_unfold; exact hJ 0#64 m2 ⟨rfl, rfl⟩

/-! ## 3. `arb_div_wp`, `arb_div_si_wp`, & `arb_inv_wp` (`29`–`31`) -/

theorem arb_div_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hCz : Γ.Has "arb_contains_zero" arbContainsZeroFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hIsZero : Γ.Has "arb_is_zero" arbIsZeroFullSpec)
    (hZero : Γ.Has "arb_zero" arbZeroSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hGetMagLo : Γ.Has "arf_get_mag_lower" arfGetMagLowerReadsSpec)
    (hMagSubLo : Γ.Has "mag_sub_lower" magSubLowerSpec)
    (hMagIsZero : Γ.Has "mag_is_zero" magIsZeroSpec)
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagDiv : Γ.Has "mag_div" magDivSpec)
    (hMagMul : Γ.Has "mag_mul" magMulSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hArfDiv : Γ.Has "arf_div_err" arfDivErrOomSpec) :
    ∀ xs m Q X, arbDivFullSpec xs m Q X → Func.wp Γ arb_div.body xs m Q X := by
  rintro ⟨ctx, res, x, y, prec, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, vy, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_div, arb_div_body]
  obtain ⟨hrx, hry, hmSlot0⟩ :=
    arbBinPre_extract (by framecalc using hm : (ArbBinPre st res x y vx vy ⋆ _) m)
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  refine wp_join0_same (vx = .indet ∨ vy = .indet ∨ vy.contains 0) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbBinRest st res x y vx vy ⋆ R,
      hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
          rfl (fun _ _ _ _ _ => trivial) (fun _ h => absurd h (by decide)) (by framecalc using hm1)⟩
  intro _ hJind
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hxf _h
  · wp_unfold
    exact hJind (Or.inl (by
      cases vx with | indet => rfl | ball _ => simp [ArbVal.isFinite] at hxf))
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vy, hwf, hry, ?_⟩; dsimp only
  fbranch hyf _h
  · wp_unfold
    exact hJind (Or.inr (Or.inl (by
      cases vy with | indet => rfl | ball _ => simp [ArbVal.isFinite] at hyf)))
  wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine wp_call_spec hCz ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vy, _, hwf, hry, by framecalc using hmU, fun cz h01 h0iff => ?_⟩; dsimp only
  fbranch hczNz hcz0
  · have hcz1 : cz = 1#64 := h01.resolve_left hczNz
    wp_unfold; exact hJind (Or.inr (Or.inr (Classical.byContradiction fun hn =>
      absurd (h0iff.mpr hn) hczNz)))
  have hvyNot0 : ¬ vy.contains 0 := h0iff.mp hcz0
  have hdom : ∀ rx ry : CReal, vx.contains rx → vy.contains ry → ry ≠ 0 :=
    fun _ _ _ hy h0 => hvyNot0 (h0 ▸ hy)
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl (by assumption)
  obtain ⟨by_, rfl⟩ : ∃ by_, vy = .ball by_ := by
    cases vy with | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl (by assumption)
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .ball bx, hwf, hrx, fun rc h01 h1iff => ?_⟩; dsimp only
  fbranch hx1 _h
  · obtain ⟨b, hb, h1, h2⟩ := h1iff.mp (h01.resolve_left hx1); cases hb
    refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbBinRest st res x y _ _ ⋆ R,
      hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold
        refine (hQ 1#64 st (.ball (RatBall.point 0)) m1 (Or.inr rfl) hwf
          (PoolState.Extends.refl st)).1 rfl (fun rx ry hx hy hne => ?_) (fun _ _ => hdom)
          (by framecalc using hm1)
        dsimp only; rw [ArbVal.isZero_eq_zero rfl h1 h2 hx, CReal.div_eq_mul_inv, CReal.zero_mul]
        exact CReal.inBall_point 0⟩
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine arb_ctx_alloc_one_wp hAlloc (sz := 96) (by decide) (by decide) (by decide)
    (by framecalc using hm)
    (fun mF hmF => by
      fbranch _h hne; rotate_left; · exact absurd rfl hne
      have hmS := (arbBinPre_extract
        (by framecalc using hmF : (ArbBinPre st res x y _ _ ⋆ _) mF)).2.2
      wp_unfold; exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf (PoolState.Extends.refl st)).2
        rfl (by framecalc using hmS))
    fun m1 _ _ _ h96Le hscrNz hm1 => ?_
  fbranch h0 _h; · exact absurd h0 hscrNz
  have hm1M := arith_carve_mag6 (by framecalc using hm1 : (region scrPtr 96 ⋆ _) m1)
  obtain ⟨_, hry1, _⟩ :=
    arbBinPre_extract (by framecalc using hm1M : (ArbBinPre st res x y _ _ ⋆ _) m1)
  obtain ⟨_, _, ⟨rfl, rfl⟩, hrfy1, hrmy1⟩ := hry1
  obtain ⟨hcap2, hpos2, hfit2, hm1U⟩ := arbCtxPtrs_unpack
    (by framecalc using hm1M : (ArbCtxPtrs ctx poolPtr st (scrPtr + 96#64) (scrCap - 96) ⋆ _) m1)
  wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm1U), ?_⟩
  refine wp_call_spec hGetMagLo ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite by_.mid, _, hwf, hrfy1, by framecalc using hm1U, fun vayLo m2 hayLo hm2 => ?_⟩
  dsimp only; wp_unfold; simp only [bv64_sext1_mul16]
  have hayNn := arith_magWord_val_nonneg_opt (by framecalc using hm2 : (MagAt scrPtr vayLo ⋆ _) m2)
  obtain ⟨_, hry2, _⟩ :=
    arbBinPre_extract (by framecalc using hm2 : (ArbBinPre st res x y _ _ ⋆ _) m2)
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, hrmy2⟩ := hry2
  refine wp_mag_sub_lower_reads hMagSubLo (MagReads.of_magAt (by framecalc using hm2)) hrmy2
    (by framecalc using hm2) fun vdenLo m3 hdenLo hm3 => ?_
  have hdenNn := arith_magWord_val_nonneg_opt
    (by framecalc using hm3 : (MagAt (scrPtr + 16#64) vdenLo ⋆ _) m3)
  have hcollapse6 : ∀ {P : Mem 64 → Prop} {m' : Mem 64},
      (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆
        MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆ MagSlot (scrPtr + 80#64) ⋆ P) m' →
      (region scrPtr 96 ⋆ P) m' := fun {P} {m'} hm' => by
    exact arith_collapse_mag6 (p := scrPtr) (by framecalc using hm' :
      (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆
        MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆ MagSlot (scrPtr + 80#64) ⋆ _) m')
  refine wp_join_vars1 (fun (okF : BitVec 64) mF => ∃ (stF : PoolState) (vres : ArbVal),
      stF.Wf ∧ st.Extends stF ∧ (okF = 0#64 ∨ okF = 1#64) ∧
      (okF = 1#64 → ∀ rx ry, CReal.inBall rx bx → CReal.inBall ry by_ → vres.contains (rx / ry)) ∧
      ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 96#64) (scrCap - 96) ⋆ region scrPtr 96 ⋆
        ArbBinRest stF res x y (.ball bx) (.ball by_) ⋆ R) mF)
    (fun _ okF mF ⟨stF, vres, hwfF, hExtF, hokF01, hinc, hmF⟩ => by
      dsimp only [Blocks.get_here]
      obtain ⟨hok1, hok2, hctxF⟩ :=
        arbCtxPtrs_restore_after_sub (sz := 96) hcap58 hscrPos hscrFit h96Le
          (by framecalc using hmF :
          (ArbCtxPtrs ctx poolPtr stF (scrPtr + 96#64) (scrCap - 96) ⋆ region scrPtr 96 ⋆
            ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
              ArbBinRest stF res x y (.ball bx) (.ball by_) ⋆ R)) mF)
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      rcases hokF01 with rfl | rfl
      · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hctxF
        exact (hQ 0#64 stF .indet _ (Or.inl rfl) hwfF hExtF).2 rfl (by framecalc using hctxF)
      · simp only [↓reduceIte] at hctxF
        exact (hQ 1#64 stF vres _ (Or.inr rfl) hwfF hExtF).1 rfl
          (fun rx ry hx hy _ => hinc rfl rx ry hx hy) (fun _ _ => hdom)
          (by framecalc using hctxF)) ?_
  intro Jf hJf
  wp_unfold; simp only [bv64_sext1_mul16]
  refine wp_call_spec hMagIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨vdenLo, _, by framecalc using hm3, ?_⟩; dsimp only
  fbranch hdz1 hdz0
  · have hm3C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm3 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 96#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 96)) ⋆ BiPool.At poolPtr st ⋆
        region (scrPtr + 96#64) (scrCap - 96) ⋆
        (MagAt scrPtr vayLo ⋆ MagAt (scrPtr + 16#64) vdenLo ⋆ MagSlot (scrPtr + 32#64) ⋆
          MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆ MagSlot (scrPtr + 80#64) ⋆
          ArbBinPre st res x y (.ball bx) (.ball by_) ⋆ R)) m3)
    have hm3s := (arbBinPre_extract
      (by framecalc using hm3C : (ArbBinPre st res x y _ _ ⋆ _) m3)).2.2
    refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, _, hwf, by framecalc using hm3s, fun m4 hm4 => by
      dsimp only; wp_unfold
      have hm4s := arith_magAt_to_slot_sep (by framecalc using hm4 : (MagAt scrPtr _ ⋆ _) m4)
      have hm4s :=
        arith_magAt_to_slot_sep (by framecalc using hm4s : (MagAt (scrPtr + 16#64) _ ⋆ _) m4)
      have hm4R := hcollapse6 (m' := m4) (by framecalc using hm4s)
      exact hJf 1#64 m4 ⟨st, .indet, hwf, PoolState.Extends.refl st, Or.inr rfl,
        fun _ _ _ _ _ => trivial, by simp only [↓reduceIte]; framecalc using hm4R⟩⟩
  have hdenNz : vdenLo ≠ some 0 := fun h => by simp [h] at hdz0
  obtain ⟨hrx3, hry3, _⟩ :=
    arbBinPre_extract (by framecalc using hm3 : (ArbBinPre st res x y _ _ ⋆ _) m3)
  obtain ⟨_, _, ⟨rfl, rfl⟩, hrfx3, hrmx3⟩ := hrx3
  wp_unfold; simp only [bv64_sext2_mul16]
  refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm3), ?_⟩
  refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, _, hwf, hrfx3, by framecalc using hm3, fun vaxHi m4 haxHi _ hm4 => ?_⟩
  dsimp only; wp_unfold; simp only [bv64_sext1_mul16, bv64_sext3_mul16]
  obtain ⟨hrx4, hry4, _⟩ :=
    arbBinPre_extract (by framecalc using hm4 : (ArbBinPre st res x y _ _ ⋆ _) m4)
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, hrmx4⟩ := hrx4
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, hrmy4⟩ := hry4
  refine arith_wp_mag_div_reads hMagDiv hrmx4 (MagReads.of_magAt (by framecalc using hm4))
    (by framecalc using hm4) fun vt1 m5 ht1 hm5 => ?_
  wp_unfold; simp only [bv64_sext2_mul16, bv64_sext4_mul16]
  refine arith_wp_mag_div_reads hMagDiv (MagReads.of_magAt (by framecalc using hm5))
    (MagReads.of_magAt (by framecalc using hm5)) (by framecalc using hm5) fun vq1 m6 hq1 hm6 => ?_
  wp_unfold; simp only [bv64_sext4_mul16]
  obtain ⟨_, hry6, _⟩ :=
    arbBinPre_extract (by framecalc using hm6 : (ArbBinPre st res x y _ _ ⋆ _) m6)
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, hrmy6⟩ := hry6
  refine arith_wp_mag_mul_reads hMagMul (MagReads.of_magAt (by framecalc using hm6)) hrmy6
    (arith_magAt_to_slot_sep (by framecalc using hm6 : (MagAt (scrPtr + 64#64) vq1 ⋆ _) m6))
    fun vq2 m7 hq2 hm7 => ?_
  wp_unfold; simp only [bv64_sext1_mul16, bv64_sext4_mul16]
  refine arith_wp_mag_div_reads hMagDiv (MagReads.of_magAt (by framecalc using hm7))
    (MagReads.of_magAt (by framecalc using hm7))
    (arith_magAt_to_slot_sep (by framecalc using hm7 : (MagAt (scrPtr + 64#64) vq2 ⋆ _) m7))
    fun vt2 m8 ht2 hm8 => ?_
  wp_unfold; simp only [bv64_sext3_mul16, bv64_sext4_mul16]
  refine arith_wp_mag_add_reads hMagAdd (MagReads.of_magAt (by framecalc using hm8))
    (MagReads.of_magAt (by framecalc using hm8))
    (arith_magAt_to_slot_sep (by framecalc using hm8 : (MagAt (scrPtr + 48#64) vt1 ⋆ _) m8))
    fun vrprop m9 hrprop hm9 => ?_
  wp_unfold; simp only [bv64_sext5_mul16]
  have hm9C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm9 :
    (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 96#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 96)) ⋆ BiPool.At poolPtr st ⋆
      region (scrPtr + 96#64) (scrCap - 96) ⋆
      (MagAt scrPtr vayLo ⋆ MagAt (scrPtr + 16#64) vdenLo ⋆ MagAt (scrPtr + 32#64) vaxHi ⋆
        MagAt (scrPtr + 48#64) vrprop ⋆ MagAt (scrPtr + 64#64) vt2 ⋆ MagSlot (scrPtr + 80#64) ⋆
        ArbBinPre st res x y (.ball bx) (.ball by_) ⋆ R)) m9)
  obtain ⟨_, _, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hm9Sp⟩ :=
    arbBinPre_split_arf (by framecalc using hm9C : (ArbBinPre st res x y _ _ ⋆ _) m9)
  refine wp_call_spec hArfDiv ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 96#64, st, scrCap - 96, .finite bx.mid, .finite by_.mid, _,
    hwf, by framecalc using hm9Sp, fun ok st1 vr verr m10 h01 hwf1 hExt1 => ?_⟩
  constructor
  · intro h1 hcov hm10; subst h1; dsimp only
    refine wp_join0 (fun m' => Jf (1#64, ()) m')
      (fun _ m' h => by dsimp only [Blocks.get_here]; wp_unfold; exact h) ?_
    intro _ hJ1
    fbranch _h hne; rotate_left; · exact absurd hne (by decide)
    wp_unfold; simp only [bv64_sext3_mul16, bv64_sext5_mul16]
    refine arith_wp_mag_add_reads hMagAdd (MagReads.of_magAt (by framecalc using hm10))
      (MagReads.of_magAt (by framecalc using hm10)) (by framecalc using hm10)
      fun vrad m11 hleRad hm11 => ?_
    obtain ⟨vres, hrel, hm11p⟩ := arbAt_pack_auto (by framecalc using hm11 :
      (ArfAt st1 res vr ⋆ MagAt (res + 24#64) vrad ⋆ _) m11)
    have hm11r := arbBinRest_join_arf (vx := .ball bx) (vy := .ball by_) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (by framecalc using hm11p :
        (ArfBinRest st1 res x y (.finite bx.mid) (.finite by_.mid) ⋆
          MagBinRest (res + 24#64) (x + 24#64) (y + 24#64) (some bx.rad) (some by_.rad) ⋆ _) m11)
    refine wp_arb_normalize_fin hFin hIndet hwf1 (by framecalc using hm11r) fun m12 hm12 => ?_
    have hm12s := arith_magAt_to_slot_sep (by framecalc using hm12 : (MagAt scrPtr _ ⋆ _) m12)
    have hm12s :=
      arith_magAt_to_slot_sep (by framecalc using hm12s : (MagAt (scrPtr + 16#64) _ ⋆ _) m12)
    have hm12s :=
      arith_magAt_to_slot_sep (by framecalc using hm12s : (MagAt (scrPtr + 32#64) _ ⋆ _) m12)
    have hm12s :=
      arith_magAt_to_slot_sep (by framecalc using hm12s : (MagAt (scrPtr + 48#64) _ ⋆ _) m12)
    have hm12s :=
      arith_magAt_to_slot_sep (by framecalc using hm12s : (MagAt (scrPtr + 64#64) _ ⋆ _) m12)
    have hm12s :=
      arith_magAt_to_slot_sep (by framecalc using hm12s : (MagAt (scrPtr + 80#64) _ ⋆ _) m12)
    have hm12R := hcollapse6 (m' := m12) (by framecalc using hm12s)
    wp_unfold; exact hJ1 m12 (hJf 1#64 m12 ⟨st1, vres, hwf1, hExt1, Or.inr rfl,
      fun _ rx ry hx hy => arb_div_ball_sound hayLo hdenLo hdenNz haxHi ht1 hq1 hq2 ht2 hrprop
        (fun hne => hcov bx.mid by_.mid rfl rfl hne) hleRad hrel hdenNn hayNn hx hy,
      by simp only [↓reduceIte]; framecalc using hm12R⟩)
  · intro h0 hm10; subst h0; dsimp only
    refine wp_join0 (fun m' => Jf (0#64, ()) m')
      (fun _ m' h => by dsimp only [Blocks.get_here]; wp_unfold; exact h) ?_
    intro _ hJ0
    fbranch h0' _h; · exact absurd rfl h0'
    have hm10s := arb_slot_pack
      (by framecalc using hm10 : (ArfSlot res ⋆ MagSlot (res + 24#64) ⋆ _) m10)
    have hm10r := arbBinRest_join_arf (vx := .ball bx) (vy := .ball by_) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (by framecalc using hm10s :
        (ArfBinRest st1 res x y (.finite bx.mid) (.finite by_.mid) ⋆
          MagBinRest (res + 24#64) (x + 24#64) (y + 24#64) (some bx.rad) (some by_.rad) ⋆ _) m10)
    have hm10m := arith_magAt_to_slot_sep (by framecalc using hm10r : (MagAt scrPtr _ ⋆ _) m10)
    have hm10m :=
      arith_magAt_to_slot_sep (by framecalc using hm10m : (MagAt (scrPtr + 16#64) _ ⋆ _) m10)
    have hm10m :=
      arith_magAt_to_slot_sep (by framecalc using hm10m : (MagAt (scrPtr + 32#64) _ ⋆ _) m10)
    have hm10m :=
      arith_magAt_to_slot_sep (by framecalc using hm10m : (MagAt (scrPtr + 48#64) _ ⋆ _) m10)
    have hm10m :=
      arith_magAt_to_slot_sep (by framecalc using hm10m : (MagAt (scrPtr + 64#64) _ ⋆ _) m10)
    have hm10R := hcollapse6 (m' := m10) (by framecalc using hm10m)
    wp_unfold; exact hJ0 m10 (hJf 0#64 m10 ⟨st1, .indet, hwf1, hExt1, Or.inl rfl,
      fun h => absurd h (by decide),
      by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; framecalc using hm10R⟩)

theorem arb_div_si_wp (Γ : Env)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hSetSi : Γ.Has "arb_set_si" arbSetSiFullSpec)
    (hDiv : Γ.Has "arb_div" arbDivFullSpec) :
    ∀ xs m Q X, arbDivSiFullSpec xs m Q X → Func.wp Γ arb_div_si.body xs m Q X := by
  rintro ⟨ctx, res, x, c, prec, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_div_si, arb_div_si_body]
  fbranch hc0 hcNz
  · have hmS := (arbUnaryPre_extract (by framecalc using hm : (ArbUnaryPre st res x vx ⋆ _) m)).2
    refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbUnaryRest st res x vx ⋆ R,
      hwf, by framecalc using hmS, fun m1 hm1 => by
        dsimp only; wp_unfold
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
          rfl (fun _ _ _ => trivial) (by framecalc using hm1)⟩
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine arb_ctx_alloc_one_wp hAlloc (sz := 40) (by decide) (by decide) (by decide)
    (by framecalc using hm)
    (fun mF hmF => by
      fbranch _h hne; rotate_left; · exact absurd rfl hne
      have hmS := (arbUnaryPre_extract
        (by framecalc using hmF : (ArbUnaryPre st res x vx ⋆ _) mF)).2
      wp_unfold; exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf (PoolState.Extends.refl st)).2
        rfl (by framecalc using hmS))
    fun m1 _ _ _ h40Le hscrNz hm1 => ?_
  fbranch h0 _h; · exact absurd h0 hscrNz
  have hm1S := sep_mono (P' := ArbSlot scrPtr) (fun _ h => arb_region40_to_slot h)
    (by framecalc using hm1 : (region scrPtr 40 ⋆ _) m1)
  obtain ⟨hcap2, hpos2, hfit2, hm1U⟩ := arbCtxPtrs_unpack
    (by framecalc using hm1S : (ArbCtxPtrs ctx poolPtr st (scrPtr + 40#64) (scrCap - 40) ⋆ _) m1)
  wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm1U), ?_⟩
  refine wp_call_spec hSetSi ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, by framecalc using hm1U, fun ok1 st1 m2 _ hwf1 hExt1 => ?_⟩
  constructor
  · intro h1 hm2; subst h1; dsimp only
    fjoin_vars (inv := fun okF mF => ∃ (stF : PoolState) (vres : ArbVal),
        stF.Wf ∧ st1.Extends stF ∧ (okF = 0#64 ∨ okF = 1#64) ∧
        (okF = 1#64 → ∀ r, vx.contains r → c.toInt ≠ 0 →
          vres.contains (r / CReal.ofRat (c.toInt : Rat))) ∧
        ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
          ArbCtxPtrs ctx poolPtr stF (scrPtr + 40#64) (scrCap - 40) ⋆ region scrPtr 40 ⋆
          ArbUnaryRest stF res x vx ⋆ R) mF)
    · rintro ⟨stF, vres, hwfF, hExtF, hokF01, hinc, hmF⟩
      obtain ⟨hok1, hok2, hctxF⟩ :=
        arbCtxPtrs_restore_after_sub (sz := 40) hcap58 hscrPos hscrFit h40Le
          (by framecalc using hmF :
          (ArbCtxPtrs ctx poolPtr stF (scrPtr + 40#64) (scrCap - 40) ⋆ region scrPtr 40 ⋆
            ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
              ArbUnaryRest stF res x vx ⋆ R)) mF)
      have hExtAll := PoolState.Extends.trans hExt1 hExtF
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      rcases hokF01 with rfl | rfl
      · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hctxF
        exact (hQ 0#64 stF .indet _ (Or.inl rfl) hwfF hExtAll).2 rfl (by framecalc using hctxF)
      · simp only [↓reduceIte] at hctxF
        exact (hQ 1#64 stF vres _ (Or.inr rfl) hwfF hExtAll).1 rfl (hinc rfl)
          (by framecalc using hctxF)
    · fbranch _h hne; rotate_left; · exact absurd hne (by decide)
      have hm2C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm2 :
        (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 40#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 40)) ⋆ BiPool.At poolPtr st1 ⋆
          region (scrPtr + 40#64) (scrCap - 40) ⋆
          (ArbAt st1 scrPtr (.ball (RatBall.point (c.toInt : Rat))) ⋆
            ArbUnaryPre st res x vx ⋆ R)) m2)
      have hm2u := arbUnaryPre_mono_sep hExt1
        (by framecalc using hm2C : (ArbUnaryPre st res x vx ⋆ _) m2)
      obtain ⟨hm2B, hBack⟩ := arbUnaryPre_to_binPre_fresh_y (by framecalc using hm2u :
        (ArbUnaryPre st1 res x vx ⋆ ArbAt st1 scrPtr (.ball (RatBall.point (c.toInt : Rat))) ⋆
          _) m2)
      refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 40#64, st1, scrCap - 40, vx, .ball (RatBall.point (c.toInt : Rat)),
        _, hwf1, by framecalc using hm2B, fun ok2 st2 vres m3 _ hwf2 hExt2 => ?_⟩
      constructor
      · intro h1 hdiv _ hm3; subst h1; dsimp only
        have hm3b := hBack st2 m3 _ (by framecalc using hm3)
        have hm3R :=
          arith_arbAt_to_region40_sep (by framecalc using hm3b : (ArbAt st2 scrPtr _ ⋆ _) m3)
        wp_unfold; exact hJ 1#64 m3 ⟨st2, vres, hwf2, hExt2, Or.inr rfl,
          fun _ r hr hcne => hdiv r (CReal.ofRat (c.toInt : Rat)) hr (CReal.inBall_point _)
            (fun h0 => hcne (congrArg Rat.num (CReal.ofRat_inj.mp h0))),
          by simp only [↓reduceIte]; framecalc using hm3R⟩
      · intro h0 hm3; subst h0; dsimp only
        have hm3b := hBack st2 m3 _ (by framecalc using hm3)
        have hm3R :=
          arith_arbAt_to_region40_sep (by framecalc using hm3b : (ArbAt st2 scrPtr _ ⋆ _) m3)
        wp_unfold; exact hJ 0#64 m3 ⟨st2, .indet, hwf2, hExt2, Or.inl rfl,
          fun h => absurd h (by decide),
          by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; framecalc using hm3R⟩
  · intro h0 hm2; subst h0; dsimp only
    fjoin_vars (inv := fun okF mF => okF = 0#64 ∧ mF = m2)
    · rintro ⟨rfl, rfl⟩
      have hm2C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm2 :
        (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 40#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 40)) ⋆ BiPool.At poolPtr st1 ⋆
          region (scrPtr + 40#64) (scrCap - 40) ⋆ (ArbSlot scrPtr ⋆ ArbUnaryPre st res x vx ⋆
            R)) mF)
      have hm2u := arbUnaryPre_mono_sep hExt1
        (by framecalc using hm2C : (ArbUnaryPre st res x vx ⋆ _) mF)
      have hm2s := (arbUnaryPre_extract hm2u).2
      have hm2R := arith_arbSlot_to_region40_sep (by framecalc using hm2s : (ArbSlot scrPtr ⋆ _) mF)
      obtain ⟨hok1, hok2, hctxF⟩ :=
        arbCtxPtrs_restore_after_sub (sz := 40) hcap58 hscrPos hscrFit h40Le
          (by framecalc using hm2R :
          (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 40#64) (scrCap - 40) ⋆ region scrPtr 40 ⋆
            (ArbSlot res ⋆ ArbUnaryRest st1 res x vx ⋆ R)) mF)
      wp_unfold; exact ⟨hok1, hok2, (hQ 0#64 st1 .indet _ (Or.inl rfl) hwf1 hExt1).2 rfl
        (by framecalc using hctxF)⟩
    · fbranch h0' _h; · exact absurd rfl h0'
      wp_unfold; exact hJ 0#64 m2 ⟨rfl, rfl⟩

theorem arb_inv_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hOne : Γ.Has "arb_one" arbOneSpec)
    (hDiv : Γ.Has "arb_div" arbDivFullSpec) :
    ∀ xs m Q X, arbInvFullSpec xs m Q X → Func.wp Γ arb_inv.body xs m Q X := by
  rintro ⟨ctx, res, x, prec, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, _hprec, hm, hQ⟩
  dsimp only [Func.wp, arb_inv, arb_inv_body]
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine arb_ctx_alloc_one_wp hAlloc (sz := 40) (by decide) (by decide) (by decide)
    (by framecalc using hm)
    (fun mF hmF => by
      fbranch _h hne; rotate_left; · exact absurd rfl hne
      have hmS := (arbUnaryPre_extract
        (by framecalc using hmF : (ArbUnaryPre st res x vx ⋆ _) mF)).2
      wp_unfold; exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf (PoolState.Extends.refl st)).2
        rfl (by framecalc using hmS))
    fun m1 _ _ _ h40Le hscrNz hm1 => ?_
  fbranch h0 _h; · exact absurd h0 hscrNz
  have hm1S := sep_mono (P' := ArbSlot scrPtr) (fun _ h => arb_region40_to_slot h)
    (by framecalc using hm1 : (region scrPtr 40 ⋆ _) m1)
  refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, by framecalc using hm1S, fun m2 hm2 => ?_⟩; dsimp only
  obtain ⟨hm2B, hBack⟩ := arbUnaryPre_to_binPre_fresh_x
    (by framecalc using hm2 : (ArbUnaryPre st res x vx ⋆ ArbAt st scrPtr (.ball (RatBall.point 1)) ⋆
      _) m2)
  refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 40#64, st, scrCap - 40, .ball (RatBall.point 1), vx, _,
    hwf, by framecalc using hm2B, fun ok st1 vres m3 _ hwf1 hExt1 => ?_⟩
  constructor
  · intro h1 hdiv hdom hm3; subst h1; dsimp only
    have hm3b := hBack st1 m3 _ (by framecalc using hm3)
    have hm3R := arith_arbAt_to_region40_sep (by framecalc using hm3b : (ArbAt st1 scrPtr _ ⋆ _) m3)
    obtain ⟨hok1, hok2, hctxF⟩ :=
      arbCtxPtrs_restore_after_sub (sz := 40) hcap58 hscrPos hscrFit h40Le
        (by framecalc using hm3R :
        (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 40#64) (scrCap - 40) ⋆ region scrPtr 40 ⋆
          (ArbAt st1 res vres ⋆ ArbUnaryRest st1 res x vx ⋆ R)) m3)
    wp_unfold; refine ⟨hok1, hok2, (hQ 1#64 st1 vres _ (Or.inr rfl) hwf1 hExt1).1 rfl
      (fun r hr hne => ?_) (fun _ hfin r hr => hdom rfl hfin 1 r (CReal.inBall_point 1) hr)
      (by framecalc using hctxF)⟩
    have h1 := hdiv (CReal.ofRat 1) r (CReal.inBall_point 1) hr hne
    dsimp only at h1 ⊢; rwa [CReal.ofRat_one, CReal.div_eq_mul_inv, CReal.one_mul] at h1
  · intro h0 hm3; subst h0; dsimp only
    have hm3b := hBack st1 m3 _ (by framecalc using hm3)
    have hm3R := arith_arbAt_to_region40_sep (by framecalc using hm3b : (ArbAt st1 scrPtr _ ⋆ _) m3)
    obtain ⟨hok1, hok2, hctxF⟩ :=
      arbCtxPtrs_restore_after_sub (sz := 40) hcap58 hscrPos hscrFit h40Le
        (by framecalc using hm3R :
        (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 40#64) (scrCap - 40) ⋆ region scrPtr 40 ⋆
          (ArbSlot res ⋆ ArbUnaryRest st1 res x vx ⋆ R)) m3)
    wp_unfold; exact ⟨hok1, hok2, (hQ 0#64 st1 .indet _ (Or.inl rfl) hwf1 hExt1).2 rfl
      (by framecalc using hctxF)⟩

/-! ## 4. `arb_sqrt_wp`, `arb_pow_ui_wp`, & `arb_hypot_wp` (`32`–`34`) -/

theorem arb_sqrt_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hIsZero : Γ.Has "arb_is_zero" arbIsZeroFullSpec)
    (hZero : Γ.Has "arb_zero" arbZeroSpec)
    (hSgn : Γ.Has "arf_sgn" arfSgnReadsSpec)
    (hCmpAbs : Γ.Has "arf_cmp_abs_mag" arfCmpAbsMagReadsSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hMagSet : Γ.Has "mag_set" magSetSpec)
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hArfSqrt : Γ.Has "arf_sqrt_err" arfSqrtErrOomSpec)
    (hGetMagLo : Γ.Has "arf_get_mag_lower" arfGetMagLowerReadsSpec)
    (hMagSubLo : Γ.Has "mag_sub_lower" magSubLowerSpec)
    (hMagIsZero : Γ.Has "mag_is_zero" magIsZeroSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMagDiv : Γ.Has "mag_div" magDivSpec)
    (hMagSqrt : Γ.Has "mag_sqrt" magSqrtSpec) :
    ∀ xs m Q X, arbSqrtFullSpec xs m Q X → Func.wp Γ arb_sqrt.body xs m Q X := by
  rintro ⟨ctx, res, x, prec, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, _hprec, hm, hQ⟩
  dsimp only [Func.wp, arb_sqrt, arb_sqrt_body]
  obtain ⟨hrx, hmSlot0⟩ :=
    arbUnaryPre_extract (by framecalc using hm : (ArbUnaryPre st res x vx ⋆ _) m)
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hnf hf
  · refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbUnaryRest st res x vx ⋆ R,
      hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
          rfl (fun _ _ _ => trivial) (fun _ h => absurd h (by decide)) (by framecalc using hm1)⟩
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => exact absurd rfl (by assumption)
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .ball bx, hwf, hrx, fun rc h01 h1iff => ?_⟩; dsimp only
  fbranch hz1 _h
  · obtain ⟨b, hb, h1, h2⟩ := h1iff.mp (h01.resolve_left hz1); cases hb
    refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbUnaryRest st res x _ ⋆ R,
      hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold
        refine (hQ 1#64 st (.ball (RatBall.point 0)) m1 (Or.inr rfl) hwf
          (PoolState.Extends.refl st)).1 rfl (fun r hr _ => ?_)
          (fun _ _ r hr => by rw [ArbVal.isZero_eq_zero rfl h1 h2 hr]; exact CReal.le_refl 0)
          (by framecalc using hm1)
        rw [ArbVal.isZero_eq_zero rfl h1 h2 hr, arith_cSqrt_zero]; exact CReal.inBall_point 0⟩
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  obtain ⟨_, _, ⟨rfl, rfl⟩, hrfx, hrmx⟩ := hrx
  wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine wp_join0_same (bx.mid ≤ 0 ∨ bx.mid < bx.rad) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbUnaryRest st res x _ ⋆ R,
      hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
          rfl (fun _ _ _ => trivial) (fun _ h => absurd h (by decide)) (by framecalc using hm1)⟩
  intro _ hJneg
  refine wp_call_spec hSgn ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, _, hwf, hrfx, by framecalc using hmU, ?_⟩; dsimp only
  fbranch hsLe hsGt; · wp_unfold; exact hJneg (Or.inl (arf_sgn_gt_lt_iff.1.mp hsLe))
  have hmidPos : 0 < bx.mid := by
    by_cases h : bx.mid ≤ 0
    · exfalso; have := arf_sgn_gt_lt_iff.1.mpr h; omega
    · grind
  wp_unfold; refine wp_call_spec hCmpAbs ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, some bx.rad, _, hwf, hrfx, hrmx, by framecalc using hmU,
    fun cmp hcmp => ?_⟩; dsimp only
  have hltIff := (arf_cmp_abs_mag_ge_zero_iff (hcmp bx.mid bx.rad rfl rfl)).2
  fbranch hcLt hcGe
  · wp_unfold
    exact hJneg (Or.inr (by
      have h := hltIff.mp hcLt
      rwa [Rat.abs_of_nonneg (Rat.le_of_lt hmidPos)] at h))
  have hradLe : bx.rad ≤ bx.mid := by
    have := (arf_cmp_abs_mag_ge_zero_iff (hcmp bx.mid bx.rad rfl rfl)).1.mp hcGe
    rwa [Rat.abs_of_nonneg (Rat.le_of_lt hmidPos)] at this
  have hdom : ∀ r : CReal, CReal.inBall r bx → (0 : CReal) ≤ r := fun r hr =>
    CReal.le_trans ((CReal.ofRat_le_iff 0 _).mpr (by grind)) hr.1
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine arb_ctx_alloc_one_wp hAlloc (sz := 80) (by decide) (by decide) (by decide)
    (by framecalc using hm)
    (fun mF hmF => by
      fbranch _h hne; rotate_left; · exact absurd rfl hne
      have hmS := (arbUnaryPre_extract (by framecalc using hmF : (ArbUnaryPre st res x _ ⋆ _) mF)).2
      wp_unfold; exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf (PoolState.Extends.refl st)).2
        rfl (by framecalc using hmS))
    fun m1 _ _ _ h80Le hscrNz hm1 => ?_
  fbranch h0 _h; · exact absurd h0 hscrNz
  have hm1M := arith_carve_mag5 (by framecalc using hm1 : (region scrPtr 80 ⋆ _) m1)
  obtain ⟨hrx1, _⟩ := arbUnaryPre_extract
    (by framecalc using hm1M : (ArbUnaryPre st res x _ ⋆ _) m1)
  obtain ⟨_, _, ⟨rfl, rfl⟩, hrfx1, hrmx1⟩ := hrx1
  obtain ⟨xmR, xeR, hwfR, hvalR, hldr0, hldr1⟩ := MagReads.load_pair hrmx1
  wp_unfold; simp only [bv64_sext3_mul16]
  refine wp_call_spec hMagSet ?_; dsimp only [vals, Arg.val]
  refine ⟨xmR, xeR, _, hldr0, hldr1, hwfR, by framecalc using hm1M, fun m2 hm2 => ?_⟩
  dsimp only; rw [hvalR] at hm2
  obtain ⟨hcap2, hpos2, hfit2, hm2U⟩ := arbCtxPtrs_unpack
    (by framecalc using hm2 : (ArbCtxPtrs ctx poolPtr st (scrPtr + 80#64) (scrCap - 80) ⋆ _) m2)
  obtain ⟨hrx2, _⟩ := arbUnaryPre_extract
    (by framecalc using hm2U : (ArbUnaryPre st res x _ ⋆ _) m2)
  obtain ⟨_, _, ⟨rfl, rfl⟩, hrfx2, _⟩ := hrx2
  wp_unfold; simp only [bv64_sext4_mul16]
  refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, _, hwf, hrfx2, by framecalc using hm2U, fun vax m3 hax _ hm3 => ?_⟩
  dsimp only; wp_unfold; simp only [bv64_sext3_mul16, bv64_sext4_mul16]
  refine arith_wp_mag_add_reads hMagAdd (MagReads.of_magAt (by framecalc using hm3))
    (MagReads.of_magAt (by framecalc using hm3))
    (arith_magAt_to_slot_sep (by framecalc using hm3 : (MagAt (scrPtr + 64#64) vax ⋆ _) m3))
    fun vxhi m4 hxhi hm4 => ?_
  have hxhi' : magLe (magAddOpt (some bx.mid.abs) (some bx.rad)) vxhi := magLe_add_trans hax hxhi
  have hm4C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm4 :
    (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 80#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 80)) ⋆ BiPool.At poolPtr st ⋆
      region (scrPtr + 80#64) (scrCap - 80) ⋆
      (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆
        MagAt (scrPtr + 48#64) (some bx.rad) ⋆ MagAt (scrPtr + 64#64) vxhi ⋆
        ArbUnaryPre st res x (.ball bx) ⋆ R)) m4)
  obtain ⟨_, _, ⟨rfl, rfl⟩, hm4Sp⟩ :=
    arbUnaryPre_split_arf (by framecalc using hm4C : (ArbUnaryPre st res x _ ⋆ _) m4)
  refine wp_call_spec hArfSqrt ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 80#64, st, scrCap - 80, .finite bx.mid, _,
    hwf, by framecalc using hm4Sp, fun ok st1 vr verr m5 h01 hwf1 hExt1 => ?_⟩
  have hcollapse5 : ∀ {P : Mem 64 → Prop} {m' : Mem 64},
      (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆
        MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆ P) m' →
      (region scrPtr 80 ⋆ P) m' := fun {P} {m'} hm' => by
    exact arith_collapse_mag5 (p := scrPtr) (by framecalc using hm' :
      (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ MagSlot (scrPtr + 32#64) ⋆
        MagSlot (scrPtr + 48#64) ⋆ MagSlot (scrPtr + 64#64) ⋆ _) m')
  have hRestore : ∀ (ok' : BitVec 64) (vres : ArbVal) (m6 : Mem 64),
      (ok' = 0#64 ∨ ok' = 1#64) →
      (ok' = 1#64 → ∀ r, CReal.inBall r bx → vres.contains (cSqrt r)) →
      ((if ok' = 1#64 then ArbAt st1 res vres else ArbSlot res) ⋆
        ArbCtxPtrs ctx poolPtr st1 (scrPtr + 80#64) (scrCap - 80) ⋆ region scrPtr 80 ⋆
        ArbUnaryRest st1 res x (.ball bx) ⋆ R) m6 →
      storeOk m6 i64 (ctx + 8#64) ∧
      storeOk (storeMem m6 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
      Q (ok', ()) (storeMem (storeMem m6 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := fun ok' vres m6 hok' hinc hm6 => by
    obtain ⟨hok1, hok2, hctxF⟩ :=
      arbCtxPtrs_restore_after_sub (sz := 80) hcap58 hscrPos hscrFit h80Le (by framecalc using hm6 :
        (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 80#64) (scrCap - 80) ⋆ region scrPtr 80 ⋆
          ((if ok' = 1#64 then ArbAt st1 res vres else ArbSlot res) ⋆
            ArbUnaryRest st1 res x (.ball bx) ⋆ R)) m6)
    refine ⟨hok1, hok2, ?_⟩
    rcases hok' with rfl | rfl
    · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hctxF
      exact (hQ 0#64 st1 .indet _ (Or.inl rfl) hwf1 hExt1).2 rfl (by framecalc using hctxF)
    · simp only [↓reduceIte] at hctxF
      exact (hQ 1#64 st1 vres _ (Or.inr rfl) hwf1 hExt1).1 rfl
        (fun r hr _ => hinc rfl r hr) (fun _ _ => hdom) (by framecalc using hctxF)
  constructor
  · intro h1 hcov hm5; subst h1; dsimp only
    refine wp_join0 (fun m6 => ∃ vres : ArbVal,
        (∀ r, CReal.inBall r bx → vres.contains (cSqrt r)) ∧
        (ArbAt st1 res vres ⋆ ArbCtxPtrs ctx poolPtr st1 (scrPtr + 80#64) (scrCap - 80) ⋆
          region scrPtr 80 ⋆ ArbUnaryRest st1 res x (.ball bx) ⋆ R) m6)
      (fun _ m6 ⟨vres, hinc, hm6⟩ => by
        dsimp only [Blocks.get_here]; wp_unfold
        exact hRestore 1#64 vres m6 (Or.inr rfl) (fun _ => hinc)
          (by simp only [↓reduceIte]; exact hm6)) ?_
    intro _ hJ
    fbranch _h hne; rotate_left; · exact absurd hne (by decide)
    have hcov' := hcov bx.mid rfl (Rat.le_of_lt hmidPos)
    obtain ⟨_, _, _, hm5U⟩ := arbCtxPtrs_unpack
      (by framecalc using hm5 : (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 80#64) (scrCap - 80) ⋆ _) m5)
    wp_unfold; simp only [bv64_sext1_mul16]
    refine wp_call_spec hGetMagLo ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, vr, _, hwf1, ArfReads.of_arfAt (by framecalc using hm5U), by framecalc using hm5U,
      fun vzloLo m6 hzloLo hm6 => ?_⟩
    dsimp only; wp_unfold; simp only [bv64_sext1_mul16]
    refine wp_mag_sub_lower_reads hMagSubLo (MagReads.of_magAt (by framecalc using hm6))
      (MagReads.of_magAt (by framecalc using hm6))
      (arith_magAt_to_slot_sep (by framecalc using hm6 : (MagAt (scrPtr + 16#64) vzloLo ⋆ _) m6))
      fun vzlo m7 hzlo hm7 => ?_
    have hzloNn := arith_magWord_val_nonneg_opt
      (by framecalc using hm7 : (MagAt (scrPtr + 16#64) vzlo ⋆ _) m7)
    have hm7C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm7 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 80#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 80)) ⋆ BiPool.At poolPtr st1 ⋆
        region (scrPtr + 80#64) (scrCap - 80) ⋆
        (MagAt scrPtr verr ⋆ MagAt (scrPtr + 16#64) vzlo ⋆ MagSlot (scrPtr + 32#64) ⋆
          MagAt (scrPtr + 48#64) (some bx.rad) ⋆ MagAt (scrPtr + 64#64) vxhi ⋆
          ArfAt st1 res vr ⋆ MagSlot (res + 24#64) ⋆ ArfUnaryRest st1 res x (.finite bx.mid) ⋆
          MagUnaryRest (res + 24#64) (x + 24#64) (some bx.rad) ⋆ R)) m7)
    refine wp_join0 (fun m8 => ∃ vrprop : Option Rat,
        ((bx.rad = 0 ∧ vrprop = some 0) ∨
         (bx.rad ≠ 0 ∧ vzlo ≠ some 0 ∧ magLe (magDivOpt (some bx.rad) vzlo) vrprop) ∨
         (bx.rad ≠ 0 ∧ vzlo = some 0 ∧ magSqrtUpper vxhi vrprop)) ∧
        (MagAt (scrPtr + 32#64) vrprop ⋆ MagAt scrPtr verr ⋆ MagAt (scrPtr + 16#64) vzlo ⋆
          MagAt (scrPtr + 48#64) (some bx.rad) ⋆ MagAt (scrPtr + 64#64) vxhi ⋆
          ArfAt st1 res vr ⋆ MagSlot (res + 24#64) ⋆
          ArfUnaryRest st1 res x (.finite bx.mid) ⋆
          MagUnaryRest (res + 24#64) (x + 24#64) (some bx.rad) ⋆
          ArbCtxPtrs ctx poolPtr st1 (scrPtr + 80#64) (scrCap - 80) ⋆ R) m8) ?_ ?_; rotate_left
    · intro _ hJp
      wp_unfold; simp only [bv64_sext3_mul16]
      refine wp_call_spec hMagIsZero ?_; dsimp only [vals, Arg.val]
      refine ⟨some bx.rad, _, by framecalc using hm7C, ?_⟩; dsimp only
      fbranch hxr0 hxrNz
      · have hrad0 : bx.rad = 0 := Classical.byContradiction fun h => by simp [h] at hxr0
        wp_unfold; simp only [bv64_sext2_mul16]
        refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
        refine ⟨_, by framecalc using hm7C, fun m8 hm8 => by
          dsimp only; wp_unfold; exact hJp m8 ⟨some 0, Or.inl ⟨hrad0, rfl⟩, by framecalc using hm8⟩⟩
      have hradNz : bx.rad ≠ 0 := fun h => by simp [h] at hxrNz
      refine wp_group_fwd0 hJp fun _ hJp => ?_
      wp_unfold; simp only [bv64_sext1_mul16]
      refine wp_call_spec hMagIsZero ?_; dsimp only [vals, Arg.val]
      refine ⟨vzlo, _, by framecalc using hm7C, ?_⟩; dsimp only
      fbranch hzl0 hzlNz
      · have hzloNz : vzlo ≠ some 0 := fun h => by simp [h] at hzl0
        wp_unfold; simp only [bv64_sext1_mul16, bv64_sext2_mul16, bv64_sext3_mul16]
        refine arith_wp_mag_div_reads hMagDiv (MagReads.of_magAt (by framecalc using hm7C))
          (MagReads.of_magAt (by framecalc using hm7C)) (by framecalc using hm7C)
          fun vrp m8 hdiv hm8 => by
            wp_unfold
            exact hJp m8 ⟨vrp, Or.inr (Or.inl ⟨hradNz, hzloNz, hdiv⟩), by framecalc using hm8⟩
      · have hzlo0 : vzlo = some 0 := Classical.byContradiction fun h => by simp [h] at hzlNz
        obtain ⟨xm8, xe8, hwf8, hval8, hld80, hld81⟩ :=
          MagReads.load_pair (MagReads.of_magAt
            (by framecalc using hm7C : (MagAt (scrPtr + 64#64) vxhi ⋆ _) m7))
        wp_unfold; simp only [bv64_sext2_mul16, bv64_sext4_mul16]
        refine wp_call_spec hMagSqrt ?_; dsimp only [vals, Arg.val]
        refine ⟨xm8, xe8, _, hld80, hld81, hwf8, by framecalc using hm7C, fun vrp m8 hsq hm8 => by
          dsimp only; rw [hval8] at hsq; wp_unfold
          exact hJp m8 ⟨vrp, Or.inr (Or.inr ⟨hradNz, hzlo0, hsq⟩), by framecalc using hm8⟩⟩
    intro _ m8 ⟨vrprop, hrpSpec, hm8⟩; dsimp only [Blocks.get_here]
    have hrpNn := arith_magWord_val_nonneg_opt
      (by framecalc using hm8 : (MagAt (scrPtr + 32#64) vrprop ⋆ _) m8)
    wp_unfold; simp only [bv64_sext2_mul16]
    refine arith_wp_mag_add_reads hMagAdd (MagReads.of_magAt (by framecalc using hm8))
      (MagReads.of_magAt (by framecalc using hm8)) (by framecalc using hm8)
      fun vrad m9 hleRad hm9 => ?_
    obtain ⟨vres, hrel, hm9p⟩ := arbAt_pack_auto (by framecalc using hm9 :
      (ArfAt st1 res vr ⋆ MagAt (res + 24#64) vrad ⋆ _) m9)
    have hm9r := arbUnaryRest_join_arf (vx := .ball bx) ⟨rfl, rfl⟩ (by framecalc using hm9p :
      (ArfUnaryRest st1 res x (.finite bx.mid) ⋆
        MagUnaryRest (res + 24#64) (x + 24#64) (some bx.rad) ⋆ _) m9)
    refine wp_arb_normalize_fin hFin hIndet hwf1 (by framecalc using hm9r) fun m10 hm10 => ?_
    have hm10s := arith_magAt_to_slot_sep (by framecalc using hm10 : (MagAt scrPtr _ ⋆ _) m10)
    have hm10s :=
      arith_magAt_to_slot_sep (by framecalc using hm10s : (MagAt (scrPtr + 16#64) _ ⋆ _) m10)
    have hm10s :=
      arith_magAt_to_slot_sep (by framecalc using hm10s : (MagAt (scrPtr + 32#64) _ ⋆ _) m10)
    have hm10s :=
      arith_magAt_to_slot_sep (by framecalc using hm10s : (MagAt (scrPtr + 48#64) _ ⋆ _) m10)
    have hm10s :=
      arith_magAt_to_slot_sep (by framecalc using hm10s : (MagAt (scrPtr + 64#64) _ ⋆ _) m10)
    have hm10R := hcollapse5 (m' := m10) (by framecalc using hm10s)
    wp_unfold; exact hJ m10 ⟨vres, fun r hr =>
      arb_sqrt_ball_sound hmidPos hradLe hxhi' hcov' hzloLo hzlo hrpSpec hleRad hzloNn hrpNn
        hrel hr,
      by framecalc using hm10R⟩
  · intro h0 hm5; subst h0; dsimp only
    refine wp_join0 (fun m6 => (ArbSlot res ⋆
        ArbCtxPtrs ctx poolPtr st1 (scrPtr + 80#64) (scrCap - 80) ⋆ region scrPtr 80 ⋆
        ArbUnaryRest st1 res x (.ball bx) ⋆ R) m6)
      (fun _ m6 hm6 => by
        dsimp only [Blocks.get_here]; wp_unfold
        exact hRestore 0#64 .indet m6 (Or.inl rfl) (fun h => absurd h (by decide))
          (by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hm6)) ?_
    intro _ hJ
    fbranch h0' _h; · exact absurd rfl h0'
    have hm5s := arb_slot_pack
      (by framecalc using hm5 : (ArfSlot res ⋆ MagSlot (res + 24#64) ⋆ _) m5)
    have hm5r := arbUnaryRest_join_arf (vx := .ball bx) ⟨rfl, rfl⟩ (by framecalc using hm5s :
      (ArfUnaryRest st1 res x (.finite bx.mid) ⋆
        MagUnaryRest (res + 24#64) (x + 24#64) (some bx.rad) ⋆ _) m5)
    have hm5m :=
      arith_magAt_to_slot_sep (by framecalc using hm5r : (MagAt (scrPtr + 48#64) _ ⋆ _) m5)
    have hm5m :=
      arith_magAt_to_slot_sep (by framecalc using hm5m : (MagAt (scrPtr + 64#64) _ ⋆ _) m5)
    have hm5R := hcollapse5 (m' := m5) (by framecalc using hm5m)
    wp_unfold; exact hJ m5 (by framecalc using hm5R)

theorem arb_pow_ui_wp (Γ : Env)
    (hOne : Γ.Has "arb_one" arbOneSpec)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hSet : Γ.Has "arb_set" arbSetFullSpec)
    (hMul : Γ.Has "arb_mul" arbMulFullSpec)
    (hSetRnd : Γ.Has "arb_set_round" arbSetRoundFullSpec) :
    ∀ xs m Q X, arbPowUiFullSpec xs m Q X → Func.wp Γ arb_pow_ui.body xs m Q X := by
  rintro ⟨ctx, res, x, e, prec, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_pow_ui, arb_pow_ui_body]
  obtain ⟨hrx, hmSlot0⟩ :=
    arbUnaryPre_extract (by framecalc using hm : (ArbUnaryPre st res x vx ⋆ _) m)
  fbranch he0 heNz
  · refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbUnaryRest st res x vx ⋆ R,
      hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold
        refine (hQ 1#64 st (.ball (RatBall.point 1)) m1 (Or.inr rfl) hwf
          (PoolState.Extends.refl st)).1 rfl (fun r _ => ?_) (by framecalc using hm1)
        have he0N : e.toNat = 0 := by rw [he0]; rfl
        rw [he0N, cRealPow_zero, ← CReal.ofRat_one]
        exact CReal.inBall_point 1⟩
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hnf hf
  · refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbUnaryRest st res x vx ⋆ R,
      hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
          rfl (fun _ _ => trivial) (by framecalc using hm1)⟩
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine arb_ctx_alloc_one_wp hAlloc (sz := 80) (by decide) (by decide) (by decide)
    (by framecalc using hm)
    (fun mF hmF => by
      fbranch _h hne; rotate_left; · exact absurd rfl hne
      have hmS := (arbUnaryPre_extract
        (by framecalc using hmF : (ArbUnaryPre st res x vx ⋆ _) mF)).2
      wp_unfold; exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf (PoolState.Extends.refl st)).2
        rfl (by framecalc using hmS))
    fun m1 _ _ _ h80Le hscrNz hm1 => ?_
  fbranch h0 _h; · exact absurd h0 hscrNz
  have hm1A := arith_carve_arb2 (by framecalc using hm1 : (region scrPtr 80 ⋆ _) m1)
  wp_unfold; simp only [bv64_sext1_mul40]
  refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, by framecalc using hm1A, fun m2 hm2 => ?_⟩; dsimp only
  obtain ⟨Ex, hm2Set, hBackSet⟩ := arbUnaryPre_to_fresh_set (by framecalc using hm2 :
    (ArbSlot (scrPtr + 40#64) ⋆ ArbUnaryPre st res x vx ⋆ _) m2)
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, _, hwf, by framecalc using hm2Set, fun m3 hm3 => ?_⟩; dsimp only
  have hm3r := hBackSet m3 _ (by framecalc using hm3)
  have hcollapse2 : ∀ {P : Mem 64 → Prop} {m' : Mem 64},
      (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ P) m' → (region scrPtr 80 ⋆ P) m' :=
        fun {P} {m'} hm' =>
    arith_collapse_arb2 (p := scrPtr)
      (by framecalc using hm' : (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ _) m')
  let PostInv : BitVec 64 → Mem 64 → Prop := fun ok ml =>
    ∃ (stL : PoolState) (vacc : ArbVal),
      stL.Wf ∧ st.Extends stL ∧ (ok = 0#64 ∨ ok = 1#64) ∧
      (ok = 1#64 → ∀ r, vx.contains r → vacc.contains (cRealPow r e.toNat)) ∧
      ((if ok = 1#64 then ArbAt stL scrPtr vacc ⋆ ArbSlot (scrPtr + 40#64)
        else region scrPtr 80) ⋆
        ArbCtxPtrs ctx poolPtr stL (scrPtr + 80#64) (scrCap - 80) ⋆
        ArbSlot res ⋆ ArbUnaryRest stL res x vx ⋆ R) ml
  -- Outer `while (cur != 0 && ok != 0)` loop with inner exit block
  let LoopInv : Nat → Tup Val [i64, i64] → Mem 64 → Prop := fun k vs ml =>
    let cur := vs.1; let ok := vs.2.1
    k = cur.toNat ∧
    ∃ (stL : PoolState) (vacc vbase : ArbVal) (p q : Nat),
      stL.Wf ∧ st.Extends stL ∧ (ok = 0#64 ∨ ok = 1#64) ∧
      p + q * cur.toNat = e.toNat ∧
      (ok = 1#64 → ∀ r, vx.contains r →
        vacc.contains (cRealPow r p) ∧ vbase.contains (cRealPow r q)) ∧
      ((if ok = 1#64 then ArbAt stL scrPtr vacc ⋆ ArbAt stL (scrPtr + 40#64) vbase
        else region scrPtr 80) ⋆
        ArbCtxPtrs ctx poolPtr stL (scrPtr + 80#64) (scrCap - 80) ⋆
        ArbSlot res ⋆ ArbUnaryRest stL res x vx ⋆ R) ml
  refine wp_loop_group LoopInv ?_ ?_
  · rintro L _ ⟨cur, ok, ⟨⟩⟩ ml hBack ⟨rfl, stL, vacc, vbase, p, q,
      hwfL, hExtL, hok01, hpq, hinv, hml⟩
    dsimp only [Blocks.get_here]
    refine wp_join0 (fun ml' => PostInv ok ml')
      (fun _ ml' ⟨stE, vaccE, hwfE, hExtE, hokE01, hinc, hmlE⟩ => by
        dsimp only [Blocks.get_here]
        refine wp_join_vars1 (t1 := i64) (fun okF mF => ∃ (stF : PoolState) (vres : ArbVal),
            stF.Wf ∧ stE.Extends stF ∧ (okF = 0#64 ∨ okF = 1#64) ∧
            (okF = 1#64 → ∀ r, vx.contains r → vres.contains (cRealPow r e.toNat)) ∧
            ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
              ArbCtxPtrs ctx poolPtr stF (scrPtr + 80#64) (scrCap - 80) ⋆ region scrPtr 80 ⋆
              ArbUnaryRest stF res x vx ⋆ R) mF)
          (fun _ okF mF ⟨stF, vres, hwfF, hExtF, hokF01, hincF, hmF⟩ => by
            dsimp only [Blocks.get_here]
            obtain ⟨hok1, hok2, hctxF⟩ :=
              arbCtxPtrs_restore_after_sub (sz := 80) hcap58 hscrPos hscrFit h80Le
                (by framecalc using hmF :
                (ArbCtxPtrs ctx poolPtr stF (scrPtr + 80#64) (scrCap - 80) ⋆ region scrPtr 80 ⋆
                  ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
                    ArbUnaryRest stF res x vx ⋆ R)) mF)
            have hExtAll := PoolState.Extends.trans hExtE hExtF
            wp_unfold; refine ⟨hok1, hok2, ?_⟩
            rcases hokF01 with rfl | rfl
            · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hctxF
              exact (hQ 0#64 stF .indet _ (Or.inl rfl) hwfF hExtAll).2 rfl
                (by framecalc using hctxF)
            · simp only [↓reduceIte] at hctxF
              exact (hQ 1#64 stF vres _ (Or.inr rfl) hwfF hExtAll).1 rfl (hincF rfl)
                (by framecalc using hctxF)) ?_
        intro _ hJf
        fbranch hokNz hok0
        · have hok1 : ok = 1#64 := hokE01.resolve_left hokNz
          subst hok1; simp only [↓reduceIte] at hmlE
          have hresNeAcc : res ≠ scrPtr :=
            arbSlot_ne_arbAt
              (by framecalc using hmlE : (ArbSlot res ⋆ ArbAt stE scrPtr vaccE ⋆ _) ml')
          have hmU := arbUnaryPre_of_disj hresNeAcc
            (by framecalc using hmlE : (ArbSlot res ⋆ ArbAt stE scrPtr vaccE ⋆ _) ml')
          refine wp_call_spec hSetRnd ?_; dsimp only [vals, Arg.val]
          refine ⟨poolPtr, scrPtr + 80#64, stE, scrCap - 80, vaccE, _, hwfE, by framecalc using hmU,
            fun okF stF vres mF _ hwfF hExtF => ?_⟩
          constructor
          · intro h1 hrnd _ hmF; subst h1; dsimp only
            rw [show ArbUnaryRest stF res scrPtr vaccE = ArbAt stF scrPtr vaccE by
              unfold ArbUnaryRest; simp [hresNeAcc]] at hmF
            have hmFr := arbUnaryRest_mono_sep hExtF
              (by framecalc using hmF : (ArbUnaryRest stE res x vx ⋆ _) mF)
            have hmFs := arith_arbAt_to_slot_sep
              (by framecalc using hmFr : (ArbAt stF scrPtr vaccE ⋆ _) mF)
            have hmFR := hcollapse2 (m' := mF) (by framecalc using hmFs)
            wp_unfold; exact hJf 1#64 mF ⟨stF, vres, hwfF, hExtF, Or.inr rfl,
              fun _ r hr => hrnd _ (hinc rfl r hr),
              by simp only [↓reduceIte]; framecalc using hmFR⟩
          · intro h0 hmF; subst h0; dsimp only
            rw [show ArbUnaryRest stF res scrPtr vaccE = ArbAt stF scrPtr vaccE by
              unfold ArbUnaryRest; simp [hresNeAcc]] at hmF
            have hmFr := arbUnaryRest_mono_sep hExtF
              (by framecalc using hmF : (ArbUnaryRest stE res x vx ⋆ _) mF)
            have hmFs := arith_arbAt_to_slot_sep
              (by framecalc using hmFr : (ArbAt stF scrPtr vaccE ⋆ _) mF)
            have hmFR := hcollapse2 (m' := mF) (by framecalc using hmFs)
            wp_unfold; exact hJf 0#64 mF ⟨stF, .indet, hwfF, hExtF, Or.inl rfl,
              fun h => absurd h (by decide),
              by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide,
                ↓reduceIte]; framecalc using hmFR⟩
        · subst hok0
          simp only [show (0 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmlE
          wp_unfold; exact hJf 0#64 ml' ⟨stE, .indet, hwfE, PoolState.Extends.refl stE, Or.inl rfl,
            fun h => absurd h (by decide),
            by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide,
              ↓reduceIte]; framecalc using hmlE⟩) ?_
    intro _ hJexit
    fbranch hcurNz hcur0; rotate_left
    · wp_unfold; refine hJexit ml ⟨stL, vacc, hwfL, hExtL, hok01, fun h1 r hr => ?_, ?_⟩
      · dsimp only at hpq
        rw [hcur0, show (0 : BitVec 64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at hpq
        rw [← hpq]; exact (hinv h1 r hr).1
      · rcases hok01 with rfl | rfl
        · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hml ⊢; exact hml
        · simp only [↓reduceIte] at hml ⊢
          have h1 := arith_arbAt_to_slot_sep
            (by framecalc using hml : (ArbAt stL (scrPtr + 40#64) vbase ⋆ _) ml)
          framecalc using h1
    fbranch hokNz hok0; rotate_left
    · subst hok0; dsimp only at hml; wp_unfold
      exact hJexit ml ⟨stL, .indet, hwfL, hExtL, Or.inl rfl,
        fun h => absurd h (by decide), by
          simp only [show (0 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hml
          simpa [show (0 : BitVec 64) ≠ 1#64 by decide] using hml⟩
    have hok1 : ok = 1#64 := hok01.resolve_left hokNz
    subst hok1; simp only [↓reduceIte] at hml
    have haccNeBase : scrPtr ≠ scrPtr + 40#64 :=
      arbAt_ne_arbAt
        (by framecalc using hml : (ArbAt stL scrPtr vacc ⋆ ArbAt stL (scrPtr + 40#64) vbase ⋆ _) ml)
    have hshNat : (cur >>> ((1#64 : BitVec 64).toNat % 64)).toNat = cur.toNat / 2 := by
      rw [show ((1#64 : BitVec 64).toNat % 64) = 1 by decide, bv64_shr_toNat_eq]
    -- Step 1: if ((cur & 1) != 0) ok = arb_mul(ctx, acc, acc, base, wp)
    fjoin_vars (inv := fun ok1 mA => ∃ (stA : PoolState) (vacc' : ArbVal) (p' : Nat),
        stA.Wf ∧ stL.Extends stA ∧ (ok1 = 0#64 ∨ ok1 = 1#64) ∧
        p' + (2 * q) * (cur.toNat / 2) = e.toNat ∧
        (ok1 = 1#64 → ∀ r, vx.contains r →
          vacc'.contains (cRealPow r p') ∧ vbase.contains (cRealPow r q)) ∧
        ((if ok1 = 1#64 then ArbAt stA scrPtr vacc' ⋆ ArbAt stA (scrPtr + 40#64) vbase
          else region scrPtr 80) ⋆
          ArbCtxPtrs ctx poolPtr stA (scrPtr + 80#64) (scrCap - 80) ⋆
          ArbSlot res ⋆ ArbUnaryRest stA res x vx ⋆ R) mA); rotate_left
    · fbranch hodd heven
      · have hmod1 : cur.toNat % 2 = 1 := by
          have : (cur &&& 1#64).toNat ≠ 0 := fun h0 => hodd (BitVec.eq_of_toNat_eq h0)
          rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.and_one_is_mod] at this
          omega
        have hoddEq : p + q + 2 * q * (cur.toNat / 2) = e.toNat := by
          dsimp only at hpq
          have h2 : 1 + 2 * (cur.toNat / 2) = cur.toNat := by omega
          have : q + 2 * q * (cur.toNat / 2) = q * cur.toNat := by
            calc q + 2 * q * (cur.toNat / 2) = q * (1 + 2 * (cur.toNat / 2)) := by grind
            _ = q * cur.toNat := by rw [h2]
          omega
        have hmB : (ArbBinPre stL scrPtr scrPtr (scrPtr + 40#64) vacc vbase ⋆
            ArbCtxPtrs ctx poolPtr stL (scrPtr + 80#64) (scrCap - 80) ⋆
            ArbSlot res ⋆ ArbUnaryRest stL res x vx ⋆ R) ml := by
          rw [show ArbBinPre stL scrPtr scrPtr (scrPtr + 40#64) vacc vbase =
            ArbAt stL scrPtr vacc ⋆ ArbAt stL (scrPtr + 40#64) vbase by
            unfold ArbBinPre; simp [haccNeBase]]
          framecalc using hml
        refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr + 80#64, stL, scrCap - 80, vacc, vbase, _, hwfL,
          by framecalc using hmB, fun ok1 stA vacc' mA _ hwfA hExtA => ?_⟩
        constructor
        · intro h1 hmul _ mAh; subst h1; dsimp only
          unfold ArbBinRest at mAh; simp only [↓reduceIte, haccNeBase] at mAh
          have mAhr := arbUnaryRest_mono_sep hExtA
            (by framecalc using mAh : (ArbUnaryRest stL res x vx ⋆ _) mA)
          wp_unfold; refine hJ 1#64 mA ⟨stA, vacc', p + q, hwfA, hExtA, Or.inr rfl,
            hoddEq, fun _ r hr => ?_, by simp only [↓reduceIte]; framecalc using mAhr⟩
          obtain ⟨ha, hb⟩ := hinv rfl r hr
          exact ⟨by rw [cRealPow_add]; exact hmul _ _ ha hb trivial, hb⟩
        · intro h0 mAh; subst h0; dsimp only
          unfold ArbBinRest at mAh; simp only [↓reduceIte, haccNeBase] at mAh
          have mAhr := arbUnaryRest_mono_sep hExtA
            (by framecalc using mAh : (ArbUnaryRest stL res x vx ⋆ _) mA)
          have mAhs := arith_arbAt_to_slot_sep
            (by framecalc using mAhr : (ArbAt stA (scrPtr + 40#64) vbase ⋆ _) mA)
          have mAhR := hcollapse2 (m' := mA) (by framecalc using mAhs)
          wp_unfold; exact hJ 0#64 mA ⟨stA, .indet, p + q, hwfA, hExtA, Or.inl rfl,
            hoddEq, fun h => absurd h (by decide),
            by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide,
              ↓reduceIte]; framecalc using mAhR⟩
      · have hmod0 : cur.toNat % 2 = 0 := by
          have := congrArg BitVec.toNat heven
          rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl,
            show (0 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod] at this; exact this
        dsimp only at hpq
        wp_unfold; exact hJ 1#64 ml ⟨stL, vacc, p, hwfL, PoolState.Extends.refl stL, Or.inr rfl,
          by have h2 : 2 * (cur.toNat / 2) = cur.toNat := by omega
             have : 2 * q * (cur.toNat / 2) = q * cur.toNat := by
               calc 2 * q * (cur.toNat / 2) = q * (2 * (cur.toNat / 2)) := by grind
               _ = q * cur.toNat := by rw [h2]
             omega,
          hinv, by simp only [↓reduceIte]; exact hml⟩
    rintro ⟨stA, vacc', p', hwfA, hExtA, hok101, hp'q, hinvA, hmA⟩
    -- Step 2: cur = cur >> 1; if (cur != 0 && ok != 0) ok = arb_mul(ctx, base, base, base, wp)
    wp_unfold
    let cur' : BitVec 64 := cur >>> ((1#64 : BitVec 64).toNat % 64)
    have hmeasLt : cur'.toNat < cur.toNat := by
      have hpos : 0 < cur.toNat := Nat.pos_of_ne_zero fun h => hcurNz (BitVec.eq_of_toNat_eq h)
      dsimp only [cur']; rw [hshNat]; omega
    fjoin_vars (inv := fun ok2 mB => ∃ (stB : PoolState) (vbase' : ArbVal) (q' : Nat),
        stB.Wf ∧ stA.Extends stB ∧ (ok2 = 0#64 ∨ ok2 = 1#64) ∧
        p' + q' * cur'.toNat = e.toNat ∧
        (ok2 = 1#64 → ∀ r, vx.contains r →
          vacc'.contains (cRealPow r p') ∧ vbase'.contains (cRealPow r q')) ∧
        ((if ok2 = 1#64 then ArbAt stB scrPtr vacc' ⋆ ArbAt stB (scrPtr + 40#64) vbase'
          else region scrPtr 80) ⋆
          ArbCtxPtrs ctx poolPtr stB (scrPtr + 80#64) (scrCap - 80) ⋆
          ArbSlot res ⋆ ArbUnaryRest stB res x vx ⋆ R) mB); rotate_left
    · fbranch hcur'Nz hcur'0; rotate_left
      · wp_unfold; exact hJ ok1 mA ⟨stA, vbase, q, hwfA, PoolState.Extends.refl stA, hok101,
          by have hc0 : cur'.toNat = 0 := by
               dsimp only [cur']; rw [show (1#64 : BitVec 64) = 1 from rfl]
               exact congrArg BitVec.toNat hcur'0
             have hdiv0 : cur.toNat / 2 = 0 := by rw [← hshNat]; exact hc0
             rw [hc0]; rw [hdiv0] at hp'q; simp only [Nat.mul_zero, Nat.add_zero] at hp'q ⊢
             exact hp'q,
          hinvA, hmA⟩
      fbranch hok1Nz hok10; rotate_left
      · subst hok10; wp_unfold
        exact hJ 0#64 mA ⟨stA, .indet, 2 * q, hwfA, PoolState.Extends.refl stA, Or.inl rfl,
          by dsimp only [cur']; rw [hshNat]; exact hp'q,
          fun h => absurd h (by decide), hmA⟩
      have hok1Eq : ok1 = 1#64 := hok101.resolve_left hok1Nz
      subst hok1Eq; simp only [↓reduceIte] at hmA
      have hmB := arbUnaryPre_to_binPre_self (resPtr := scrPtr + 40#64) (xPtr := scrPtr + 40#64)
        (arbUnaryPre_of_eq (by framecalc using hmA : (ArbAt stA (scrPtr + 40#64) vbase ⋆ _) mA))
      refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 80#64, stA, scrCap - 80, vbase, vbase, _, hwfA,
        by framecalc using hmB, fun ok2 stB vbase' mB _ hwfB hExtB => ?_⟩
      constructor
      · intro h1 hmul _ hmB1; subst h1; dsimp only
        rw [arbBinRest_self_eq_unaryRest] at hmB1
        rw [show ArbUnaryRest stB (scrPtr + 40#64) (scrPtr + 40#64) vbase = emp by
          unfold ArbUnaryRest; simp] at hmB1
        have hmB1a := arbAt_mono_sep hExtB
          (by framecalc using hmB1 : (ArbAt stA scrPtr _ ⋆ _) mB)
        have hmB1r := arbUnaryRest_mono_sep hExtB
          (by framecalc using hmB1a : (ArbUnaryRest stA res x _ ⋆ _) mB)
        wp_unfold; refine hJ 1#64 mB ⟨stB, vbase', 2 * q, hwfB, hExtB, Or.inr rfl,
          by dsimp only [cur']; rw [hshNat]; exact hp'q, fun _ r hr => ?_,
          by simp only [↓reduceIte]; framecalc using hmB1r⟩
        obtain ⟨ha, hb⟩ := hinvA rfl r hr
        exact ⟨ha, by rw [show 2 * q = q + q by omega, cRealPow_add]; exact hmul _ _ hb hb trivial⟩
      · intro h0 hmB1; subst h0; dsimp only
        rw [arbBinRest_self_eq_unaryRest] at hmB1
        rw [show ArbUnaryRest stB (scrPtr + 40#64) (scrPtr + 40#64) vbase = emp by
          unfold ArbUnaryRest; simp] at hmB1
        have hmB1a := arith_arbAt_to_slot_sep
          (by framecalc using hmB1 : (ArbAt stA scrPtr _ ⋆ _) mB)
        have hmB1r := arbUnaryRest_mono_sep hExtB
          (by framecalc using hmB1a : (ArbUnaryRest stA res x _ ⋆ _) mB)
        have hmB1R := hcollapse2 (m' := mB) (by framecalc using hmB1r)
        wp_unfold; exact hJ 0#64 mB ⟨stB, .indet, 2 * q, hwfB, hExtB, Or.inl rfl,
          by dsimp only [cur']; rw [hshNat]; exact hp'q, fun h => absurd h (by decide),
          by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide,
            ↓reduceIte]; framecalc using hmB1R⟩
    rintro ⟨stB, vbase', q', hwfB, hExtB, hok201, hp'q', hinvB, hmB⟩
    wp_unfold; exact hBack cur'.toNat (cur', ok2, ()) mB hmeasLt
      ⟨rfl, stB, vacc', vbase', p', q', hwfB,
        PoolState.Extends.trans hExtL (PoolState.Extends.trans hExtA hExtB),
        hok201, hp'q', hinvB, hmB⟩
  · intro L hL; wp_unfold
    refine hL e.toNat (e, 1#64, ()) m3 ⟨rfl, st, .ball (RatBall.point 1), vx, 0, 1,
      hwf, PoolState.Extends.refl st, Or.inr rfl, by dsimp only; omega,
      fun _ r hr => ⟨by rw [cRealPow_zero, ← CReal.ofRat_one]; exact CReal.inBall_point 1,
        by rw [show cRealPow r 1 = r * 1 by rfl, CReal.mul_one]; exact hr⟩,
      by simp only [↓reduceIte]; framecalc using hm3r⟩

theorem arb_hypot_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hSqr : Γ.Has "arb_sqr" arbSqrFullSpec)
    (hAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hSqrt : Γ.Has "arb_sqrt" arbSqrtFullSpec) :
    ∀ xs m Q X, arbHypotFullSpec xs m Q X → Func.wp Γ arb_hypot.body xs m Q X := by
  rintro ⟨ctx, res, x, y, prec, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, vy, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arb_hypot, arb_hypot_body]
  obtain ⟨hrx, hry, hmSlot0⟩ :=
    arbBinPre_extract (by framecalc using hm : (ArbBinPre st res x y vx vy ⋆ _) m)
  refine wp_join0_same (vx = .indet ∨ vy = .indet) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]
    refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbBinRest st res x y vx vy ⋆ R,
      hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
          rfl (fun _ _ _ _ _ => trivial) (fun _ h => absurd h (by decide)) (by framecalc using hm1)⟩
  intro _ hJind
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hxf _h
  · wp_unfold
    exact hJind (Or.inl (by
      cases vx with | indet => rfl | ball _ => simp [ArbVal.isFinite] at hxf))
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vy, hwf, hry, ?_⟩; dsimp only
  fbranch hyf _h
  · wp_unfold
    exact hJind (Or.inr (by
      cases vy with | indet => rfl | ball _ => simp [ArbVal.isFinite] at hyf))
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine arb_ctx_alloc_one_wp hAlloc (sz := 120) (by decide) (by decide) (by decide)
    (by framecalc using hm)
    (fun mF hmF => by
      fbranch _h hne; rotate_left; · exact absurd rfl hne
      have hmS := (arbBinPre_extract
        (by framecalc using hmF : (ArbBinPre st res x y _ _ ⋆ _) mF)).2.2
      wp_unfold; exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf (PoolState.Extends.refl st)).2
        rfl (by framecalc using hmS))
    fun m1 _ _ _ h120Le hscrNz hm1 => ?_
  fbranch h0 _h; · exact absurd h0 hscrNz
  have hm1A := arith_carve_arb3 (by framecalc using hm1 : (region scrPtr 120 ⋆ _) m1)
  have hcollapse3 : ∀ {P : Mem 64 → Prop} {m' : Mem 64},
      (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆ P) m' →
      (region scrPtr 120 ⋆ P) m' := fun {P} {m'} hm' => by
    exact arith_collapse_arb3 (p := scrPtr) (by framecalc using hm' :
      (ArbSlot scrPtr ⋆ ArbSlot (scrPtr + 40#64) ⋆ ArbSlot (scrPtr + 80#64) ⋆ _) m')
  refine wp_join_vars1 (fun (okF : BitVec 64) mF => ∃ (stF : PoolState) (vres : ArbVal),
      stF.Wf ∧ st.Extends stF ∧ (okF = 0#64 ∨ okF = 1#64) ∧
      (okF = 1#64 → ∀ rx ry, vx.contains rx → vy.contains ry →
        vres.contains (cSqrt (rx * rx + ry * ry))) ∧
      ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 120#64) (scrCap - 120) ⋆ region scrPtr 120 ⋆
        ArbBinRest stF res x y vx vy ⋆ R) mF)
    (fun _ okF mF ⟨stF, vres, hwfF, hExtF, hokF01, hinc, hmF⟩ => by
      dsimp only [Blocks.get_here]
      obtain ⟨hok1, hok2, hctxF⟩ :=
        arbCtxPtrs_restore_after_sub (sz := 120) hcap58 hscrPos hscrFit h120Le
          (by framecalc using hmF :
          (ArbCtxPtrs ctx poolPtr stF (scrPtr + 120#64) (scrCap - 120) ⋆ region scrPtr 120 ⋆
            ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
              ArbBinRest stF res x y vx vy ⋆ R)) mF)
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      rcases hokF01 with rfl | rfl
      · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hctxF
        exact (hQ 0#64 stF .indet _ (Or.inl rfl) hwfF hExtF).2 rfl (by framecalc using hctxF)
      · simp only [↓reduceIte] at hctxF
        exact (hQ 1#64 stF vres _ (Or.inr rfl) hwfF hExtF).1 rfl
          (fun rx ry hx hy _ => hinc rfl rx ry hx hy) (fun _ _ _ _ _ _ => trivial)
          (by framecalc using hctxF)) ?_
  intro _ hJf
  -- 1. `arb_sqr(ctx, w, x, wp)`
  obtain ⟨Ex1, hEx1M, hm1Ux, hBack1⟩ := arbBinPre_to_fresh_unary_x (by framecalc using hm1A :
    (ArbSlot scrPtr ⋆ ArbBinPre st res x y vx vy ⋆ _) m1)
  wp_unfold; refine wp_call_spec hSqr ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 120#64, st, scrCap - 120, vx, _, hwf, by framecalc using hm1Ux,
    fun ok1 st1 vw0 m2 _ hwf1 hExt1 => ?_⟩
  constructor
  · intro h1 hsqX _ hm2; subst h1; dsimp only
    fbranch h0' _h; · exact absurd h0' (by decide)
    have hm2e := sep_mono (P' := Ex1 st1) (fun _ h => hEx1M st st1 _ hExt1 h)
      (by framecalc using hm2 : (Ex1 st ⋆ _) m2)
    have hm2B := hBack1 st1 m2 _ (by framecalc using hm2e)
    -- 2. `arb_sqr(ctx, w + 1, y, wp)`
    obtain ⟨Ex2, hEx2M, hm2Uy, hBack2⟩ := arbBinPre_to_fresh_unary_y (by framecalc using hm2B :
      (ArbSlot (scrPtr + 40#64) ⋆ ArbBinPre st1 res x y vx vy ⋆ _) m2)
    wp_unfold; simp only [bv64_sext1_mul40]
    refine wp_call_spec hSqr ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 120#64, st1, scrCap - 120, vy, _, hwf1, by framecalc using hm2Uy,
      fun ok2 st2 vw1 m3 _ hwf2 hExt2 => ?_⟩
    have hExt12 := PoolState.Extends.trans hExt1 hExt2
    constructor
    · intro h1 hsqY _ hm3; subst h1; dsimp only
      fbranch h0' _h; · exact absurd h0' (by decide)
      have hm3e := sep_mono (P' := Ex2 st2) (fun _ h => hEx2M st1 st2 _ hExt2 h)
        (by framecalc using hm3 : (Ex2 st1 ⋆ _) m3)
      have hm3B := hBack2 st2 m3 _ (by framecalc using hm3e)
      have hm3w0 := arbAt_mono_sep hExt2 (by framecalc using hm3B : (ArbAt st1 scrPtr _ ⋆ _) m3)
      -- 3. `arb_add(ctx, w + 2, w, w + 1, wp)`
      have hw20 : scrPtr + 80#64 ≠ scrPtr := arbSlot_ne_arbAt
        (by framecalc using hm3w0 : (ArbSlot (scrPtr + 80#64) ⋆ ArbAt st2 scrPtr vw0 ⋆ _) m3)
      have hw21 : scrPtr + 80#64 ≠ scrPtr + 40#64 := arbSlot_ne_arbAt
        (by framecalc using hm3w0 : (ArbSlot (scrPtr + 80#64) ⋆ ArbAt st2 (scrPtr + 40#64) vw1 ⋆
          _) m3)
      have hw01 : scrPtr ≠ scrPtr + 40#64 := arbAt_ne_arbAt
        (by framecalc using hm3w0 : (ArbAt st2 scrPtr vw0 ⋆ ArbAt st2 (scrPtr + 40#64) vw1 ⋆ _) m3)
      have hm3Add : (ArbBinPre st2 (scrPtr + 80#64) scrPtr (scrPtr + 40#64) vw0 vw1 ⋆
          ArbCtxPtrs ctx poolPtr st2 (scrPtr + 120#64) (scrCap - 120) ⋆
          ArbBinPre st2 res x y vx vy ⋆ R) m3 := by
        rw [show ArbBinPre st2 (scrPtr + 80#64) scrPtr (scrPtr + 40#64) vw0 vw1 =
          ArbSlot (scrPtr + 80#64) ⋆ ArbAt st2 scrPtr vw0 ⋆ ArbAt st2 (scrPtr + 40#64) vw1 by
          unfold ArbBinPre; simp [hw20, hw21, hw01]]
        framecalc using hm3w0
      wp_unfold; simp only [bv64_sext1_mul40, bv64_sext2_mul40]
      refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 120#64, st2, scrCap - 120, vw0, vw1, _, hwf2,
        by framecalc using hm3Add, fun ok3 st3 vw2 m4 _ hwf3 hExt3 => ?_⟩
      have hExt13 := PoolState.Extends.trans hExt12 hExt3
      constructor
      · intro h1 hadd _ hm4; subst h1; dsimp only
        fbranch h0' _h; · exact absurd h0' (by decide)
        unfold ArbBinRest at hm4; simp only [hw20, hw21, hw01, ↓reduceIte] at hm4
        have hm4b := arbBinPre_mono_sep hExt3
          (by framecalc using hm4 : (ArbBinPre st2 res x y vx vy ⋆ _) m4)
        have hm4s := (arbBinPre_extract hm4b).2.2
        have hresNeW2 : res ≠ scrPtr + 80#64 := arbSlot_ne_arbAt
          (by framecalc using hm4s : (ArbSlot res ⋆ ArbAt st3 (scrPtr + 80#64) vw2 ⋆ _) m4)
        have hm4U := arbUnaryPre_of_disj hresNeW2
          (by framecalc using hm4s : (ArbSlot res ⋆ ArbAt st3 (scrPtr + 80#64) vw2 ⋆ _) m4)
        -- 4. `arb_sqrt(ctx, res, w + 2, prec)`
        wp_unfold; simp only [bv64_sext2_mul40]
        refine wp_call_spec hSqrt ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr + 120#64, st3, scrCap - 120, vw2, _, hwf3,
          (fun _ h => nomatch h), by framecalc using hm4U, fun ok4 st4 vres m5 _ hwf4 hExt4 => ?_⟩
        have hExt14 := PoolState.Extends.trans hExt13 hExt4
        constructor
        · intro h1 hsqrt _ hm5; subst h1; dsimp only
          fbranch h0' _h; · exact absurd h0' (by decide)
          unfold ArbUnaryRest at hm5; simp only [hresNeW2, ↓reduceIte] at hm5
          have hm5r := arbBinRest_mono_sep hExt4
            (by framecalc using hm5 : (ArbBinRest st3 res x y vx vy ⋆ _) m5)
          have hm5s :=
            arith_arbAt_to_slot_sep (by framecalc using hm5r : (ArbAt st3 scrPtr _ ⋆ _) m5)
          have hm5s := arith_arbAt_to_slot_sep
            (by framecalc using hm5s : (ArbAt st3 (scrPtr + 40#64) _ ⋆ _) m5)
          have hm5s := arith_arbAt_to_slot_sep
            (by framecalc using hm5s : (ArbAt st4 (scrPtr + 80#64) _ ⋆ _) m5)
          have hm5R := hcollapse3 (m' := m5) (by framecalc using hm5s)
          wp_unfold
          refine hJf 1#64 m5 ⟨st4, vres, hwf4, hExt14, Or.inr rfl, fun _ rx ry hx hy => ?_,
            by simp only [↓reduceIte]; framecalc using hm5R⟩
          exact hsqrt _ (hadd _ _ (hsqX rx hx) (hsqY ry hy) trivial)
            (CReal.add_nonneg (CReal.sq_nonneg rx) (CReal.sq_nonneg ry))
        · intro h0 hm5; subst h0; dsimp only
          fbranch _h hne; rotate_left; · exact absurd rfl hne
          unfold ArbUnaryRest at hm5; simp only [hresNeW2, ↓reduceIte] at hm5
          have hm5r := arbBinRest_mono_sep hExt4
            (by framecalc using hm5 : (ArbBinRest st3 res x y vx vy ⋆ _) m5)
          have hm5s :=
            arith_arbAt_to_slot_sep (by framecalc using hm5r : (ArbAt st3 scrPtr _ ⋆ _) m5)
          have hm5s := arith_arbAt_to_slot_sep
            (by framecalc using hm5s : (ArbAt st3 (scrPtr + 40#64) _ ⋆ _) m5)
          have hm5s := arith_arbAt_to_slot_sep
            (by framecalc using hm5s : (ArbAt st4 (scrPtr + 80#64) _ ⋆ _) m5)
          have hm5R := hcollapse3 (m' := m5) (by framecalc using hm5s)
          wp_unfold; exact hJf 0#64 m5 ⟨st4, .indet, hwf4, hExt14, Or.inl rfl,
            fun h => absurd h (by decide),
            by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide,
              ↓reduceIte]; framecalc using hm5R⟩
      · intro h0 hm4; subst h0; dsimp only
        fbranch _h hne; rotate_left; · exact absurd rfl hne
        unfold ArbBinRest at hm4; simp only [hw20, hw21, hw01, ↓reduceIte] at hm4
        have hm4b := arbBinPre_mono_sep hExt3
          (by framecalc using hm4 : (ArbBinPre st2 res x y vx vy ⋆ _) m4)
        have hm4s := (arbBinPre_extract hm4b).2.2
        have hm4s := arith_arbAt_to_slot_sep (by framecalc using hm4s : (ArbAt st3 scrPtr _ ⋆ _) m4)
        have hm4s := arith_arbAt_to_slot_sep
          (by framecalc using hm4s : (ArbAt st3 (scrPtr + 40#64) _ ⋆ _) m4)
        have hm4R := hcollapse3 (m' := m4) (by framecalc using hm4s)
        wp_unfold; exact hJf 0#64 m4 ⟨st3, .indet, hwf3, hExt13, Or.inl rfl,
          fun h => absurd h (by decide),
          by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; framecalc using hm4R⟩
    · intro h0 hm3; subst h0; dsimp only
      fbranch _h hne; rotate_left; · exact absurd rfl hne
      have hm3e := sep_mono (P' := Ex2 st2) (fun _ h => hEx2M st1 st2 _ hExt2 h)
        (by framecalc using hm3 : (Ex2 st1 ⋆ _) m3)
      have hm3B := hBack2 st2 m3 _ (by framecalc using hm3e)
      have hm3s := (arbBinPre_extract hm3B).2.2
      have hm3s := arith_arbAt_to_slot_sep (by framecalc using hm3s : (ArbAt st1 scrPtr _ ⋆ _) m3)
      have hm3R := hcollapse3 (m' := m3) (by framecalc using hm3s)
      wp_unfold; exact hJf 0#64 m3 ⟨st2, .indet, hwf2, hExt12, Or.inl rfl,
        fun h => absurd h (by decide),
        by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; framecalc using hm3R⟩
  · intro h0 hm2; subst h0; dsimp only
    fbranch _h hne; rotate_left; · exact absurd rfl hne
    have hm2e := sep_mono (P' := Ex1 st1) (fun _ h => hEx1M st st1 _ hExt1 h)
      (by framecalc using hm2 : (Ex1 st ⋆ _) m2)
    have hm2B := hBack1 st1 m2 _ (by framecalc using hm2e)
    have hm2s := (arbBinPre_extract hm2B).2.2
    have hm2R := hcollapse3 (m' := m2) (by framecalc using hm2s)
    wp_unfold; exact hJf 0#64 m2 ⟨st1, .indet, hwf1, hExt1, Or.inl rfl,
      fun h => absurd h (by decide),
      by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; framecalc using hm2R⟩

end

end LeanQbe.T.Examples.Flint.Proofs
