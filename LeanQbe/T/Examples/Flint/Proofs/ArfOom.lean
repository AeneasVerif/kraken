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
public import LeanQbe.T.Examples.Flint.Proofs.ArbArfOomAdd
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega

/-!
# Unbudgeted OOM `arf` Arithmetic WP Proofs & `flintArfOomMod_ok` (`Flint/Proofs/ArfOom.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for the `6` error-bounded arithmetic functions under their unbudgeted, aliasing-safe `ArbCtxPtrs`
OOM contracts (`arf_{add,sub,mul,div,set_fmpq,sqrt}_err_oom_wp`), assembled with `bigNumOomSegCert`,
`flintMagSegCert_pub`, `ArfCore`/`ArfConv`/`ArfOps`, `ArbArfOomShift`, and `ArbArfOomCore` via
`Spec.impl_or` into:
* `flintArfOomSegCert : SegCert (bigNumOomSpecs ++ flintMagSpecs) flintArf_fns flintArfOomSpecs`
* `flintArfOomMod_ok : ModuleOk flintArfOomEnv flintArfMod` (`106` fns, `#assert_std3`).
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

/-! ## Private `arf_div` & `arf_sqrt` Scratch & Rounding Helpers -/

private theorem oom_div_carve3 {s : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (region s 40 ⋆ P) m) :
    ∃ wRem : BitVec 64, (cell64 s wRem ⋆ MagSlot (s + 8#64) ⋆ MagSlot (s + 24#64) ⋆ P) m := by
  have hsp40 : region s 40 = (region s 8 ⋆ region (s + 8#64) 16 ⋆ region (s + 24#64) 16) := by
    have h1 := region_split (a := s) (n1 := 8) (n2 := 32) (by decide)
    have h2 := region_split (a := s + 8#64) (n1 := 16) (n2 := 16) (by decide)
    change region s (8 + 32) = _; rw [h1]
    change region s 8 ⋆ region (s + 8#64) (16 + 16) = _; rw [h2]
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 16#64 = 24#64 by decide]; ac_rfl
  rw [hsp40] at hm
  have h1 := sep_mono (fun _ h => region8_to_cell64 h) (by framecalc using hm : (region s 8 ⋆ _) m)
  rw [sep_ex_l] at h1; obtain ⟨wRem, h1⟩ := h1
  have h2 := sep_mono (P' := MagSlot (s + 8#64)) (fun _ h => region16_to_magSlot h)
    (by framecalc using h1 : (region (s + 8#64) 16 ⋆ _) m)
  have h3 := sep_mono (P' := MagSlot (s + 24#64)) (fun _ h => region16_to_magSlot h)
    (by framecalc using h2 : (region (s + 24#64) 16 ⋆ _) m)
  exact ⟨wRem, by framecalc using h3⟩

private theorem oom_div_collapse3 {s : BitVec 64} {cap : Nat} {wR : BitVec 64}
    {P : Mem 64 → Prop} {m : Mem 64} (h40 : 40 ≤ cap) (hcap : cap < 2 ^ 58)
    (hm : (cell64 s wR ⋆ MagSlot (s + 8#64) ⋆ MagSlot (s + 24#64) ⋆
      region (s + 40#64) (cap - 40) ⋆ P) m) : (region s cap ⋆ P) m := by
  have hsp40 : region s 40 = (region s 8 ⋆ region (s + 8#64) 16 ⋆ region (s + 24#64) 16) := by
    have h1 := region_split (a := s) (n1 := 8) (n2 := 32) (by decide)
    have h2 := region_split (a := s + 8#64) (n1 := 16) (n2 := 16) (by decide)
    change region s (8 + 32) = _; rw [h1]
    change region s 8 ⋆ region (s + 8#64) (16 + 16) = _; rw [h2]
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 16#64 = 24#64 by decide]; ac_rfl
  have h1 := sep_mono (P' := region s 8) (fun _ h => cell64_to_region8 h)
    (by framecalc using hm : (cell64 s wR ⋆ _) m)
  have h2 := magSlot_to_region16_sep (by framecalc using h1 : (MagSlot (s + 8#64) ⋆ _) m)
  have h3 := magSlot_to_region16_sep (by framecalc using h2 : (MagSlot (s + 24#64) ⋆ _) m)
  have h4 : ((region s 8 ⋆ region (s + 8#64) 16 ⋆ region (s + 24#64) 16) ⋆
      (region (s + 40#64) (cap - 40) ⋆ P)) m := by framecalc using h3
  rw [← hsp40] at h4
  have h5 := region_merge_step (a := 40) (b := cap - 40) (by omega)
    (by framecalc using h4 : (region s 40 ⋆ region (s + 40#64) (cap - 40) ⋆ P) m)
  rwa [show 40 + (cap - 40) = cap by omega] at h5

private theorem oom_sqrt_collapse2 {s : BitVec 64} {cap : Nat} {P : Mem 64 → Prop} {m : Mem 64}
    (h32 : 32 ≤ cap) (hcap : cap < 2 ^ 58)
    (hm : (MagSlot s ⋆ MagSlot (s + 16#64) ⋆ region (s + 32#64) (cap - 32) ⋆ P) m) :
    (region s cap ⋆ P) m := by
  have hsp32 : region s 32 = (region s 16 ⋆ region (s + 16#64) 16) := by
    rw [show (32 : Nat) = 16 + 16 by decide, region_split (by decide)]
  have h1 := magSlot_to_region16_sep (by framecalc using hm : (MagSlot s ⋆ _) m)
  have h2 := magSlot_to_region16_sep (by framecalc using h1 : (MagSlot (s + 16#64) ⋆ _) m)
  have h3 : ((region s 16 ⋆ region (s + 16#64) 16) ⋆
      (region (s + 32#64) (cap - 32) ⋆ P)) m := by framecalc using h2
  rw [← hsp32] at h3
  have h4 := region_merge_step (a := 32) (b := cap - 32) (by omega)
    (by framecalc using h3 : (region s 32 ⋆ region (s + 32#64) (cap - 32) ⋆ P) m)
  rwa [show 32 + (cap - 32) = cap by omega] at h4

private theorem oom_div_exact_rem0 {znum zden re : Int} (hdenPos : 0 < zden)
    (hrem0 : znum.emod zden = 0) :
    (znum : Rat) / (zden : Rat) * (2 : Rat) ^ re = dyadicVal (znum.ediv zden) re := by
  have hdm : zden * znum.ediv zden + znum.emod zden = znum := Int.mul_ediv_add_emod znum zden
  rw [hrem0, Int.add_zero] at hdm
  have h1 : (znum : Rat) = (zden : Rat) * (znum.ediv zden : Rat) := by
    have := congrArg (fun u : Int => (u : Rat)) hdm.symm; simpa [Rat.intCast_mul] using this
  have hne : (zden : Rat) ≠ 0 := Rat.ne_of_gt (Rat.intCast_pos.mpr hdenPos)
  have hc : (zden : Rat) * (zden : Rat)⁻¹ = 1 := Rat.mul_inv_cancel _ hne
  rw [h1, Rat.div_def, dyadicVal_eq_mul_zpow]; grind

private theorem oom_div_shift_pos_eq (a b : Nat) (e : Int) (k : Nat) :
    (((a : Int) * ((2 ^ k : Nat) : Int) : Int) : Rat) / ((b : Int) : Rat) *
        (2 : Rat) ^ (e - (k : Int)) =
      ((a : Int) : Rat) / ((b : Int) : Rat) * (2 : Rat) ^ e := by
  simp only [Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_pow, Rat.div_def]
  have h2e : ((2 : Nat) : Rat) = (2 : Rat) := rfl; rw [h2e, ← Rat.zpow_natCast]
  have hpow : (2 : Rat) ^ (k : Int) * (2 : Rat) ^ (e - (k : Int)) = (2 : Rat) ^ e := by
    rw [← Rat.zpow_add (by decide)]; congr 1; omega
  grind

private theorem oom_div_shift_neg_eq (a b : Nat) (e : Int) (k : Nat) :
    ((a : Int) : Rat) / (((b : Int) * ((2 ^ k : Nat) : Int) : Int) : Rat) *
        (2 : Rat) ^ (e + (k : Int)) =
      ((a : Int) : Rat) / ((b : Int) : Rat) * (2 : Rat) ^ e := by
  simp only [Rat.intCast_mul, Rat.intCast_natCast, Rat.natCast_pow, Rat.div_def, Rat.inv_mul_rev]
  have h2e : ((2 : Nat) : Rat) = (2 : Rat) := rfl; rw [h2e, ← Rat.zpow_natCast]
  have hinv2 : ((2 : Rat) ^ (k : Int))⁻¹ * (2 : Rat) ^ (e + (k : Int)) = (2 : Rat) ^ e := by
    rw [← Rat.zpow_neg, ← Rat.zpow_add (by decide)]; congr 1; omega
  grind

private theorem oom_div_shift_pos_bounds {xe3 ye3 sh : BitVec 64} {zx3 zy3 : Int}
    (hx3lo : -arfExpBound ≤ xe3.toInt) (hx3hi : xe3.toInt ≤ arfExpBound)
    (hy3lo : -arfExpBound ≤ ye3.toInt) (hy3hi : ye3.toInt ≤ arfExpBound)
    (hre0I : (xe3 - ye3).toInt = xe3.toInt - ye3.toInt)
    (hzx3Ne : zx3 ≠ 0) (hzy3Ne : zy3 ≠ 0)
    (hlt34 : sh.toNat < 64 * (biMaxLimbs + 1))
    (habsDiv : ((zx3.natAbs : Int) : Rat) / ((zy3.natAbs : Int) : Rat) *
      (2 : Rat) ^ (xe3.toInt - ye3.toInt) =
      (dyadicVal zx3 xe3.toInt / dyadicVal zy3 ye3.toInt).abs) :
    0 < (zx3.natAbs : Int) * ((2 ^ sh.toNat : Nat) : Int) ∧ 0 < (zy3.natAbs : Int) ∧
    -(2 ^ 60 : Int) ≤ (xe3 - ye3 - sh).toInt ∧ (xe3 - ye3 - sh).toInt ≤ 2 ^ 60 ∧
    (((zx3.natAbs : Int) * ((2 ^ sh.toNat : Nat) : Int) : Int) : Rat) /
      ((zy3.natAbs : Int) : Rat) * (2 : Rat) ^ (xe3 - ye3 - sh).toInt =
      (dyadicVal zx3 xe3.toInt / dyadicVal zy3 ye3.toInt).abs := by
  have hshI : sh.toInt = (sh.toNat : Int) :=
    bv64_toInt_eq_toNat_of_lt (by unfold biMaxLimbs at hlt34; omega)
  have hreI : (xe3 - ye3 - sh).toInt = xe3.toInt - ye3.toInt - (sh.toNat : Int) := by
    rw [bv64_toInt_sub_small
      (by rw [hre0I, hshI]; unfold arfExpBound biMaxLimbs at *; omega)
      (by rw [hre0I, hshI]; unfold arfExpBound biMaxLimbs at *; omega), hre0I, hshI]
  exact ⟨Int.mul_pos (by omega) (Int.natCast_pos.mpr (Nat.two_pow_pos _)), by omega,
    by rw [hreI]; unfold arfExpBound biMaxLimbs at *; omega,
    by rw [hreI]; unfold arfExpBound biMaxLimbs at *; omega,
    by rw [hreI, oom_div_shift_pos_eq, habsDiv]⟩

private theorem oom_div_shift_neg_bounds {xe3 ye3 sh : BitVec 64} {zx3 zy3 : Int}
    (hx3lo : -arfExpBound ≤ xe3.toInt) (hx3hi : xe3.toInt ≤ arfExpBound)
    (hy3lo : -arfExpBound ≤ ye3.toInt) (hy3hi : ye3.toInt ≤ arfExpBound)
    (hre0I : (xe3 - ye3).toInt = xe3.toInt - ye3.toInt)
    (hzx3Ne : zx3 ≠ 0) (hzy3Ne : zy3 ≠ 0)
    (hlt34 : sh.toNat < 64 * (biMaxLimbs + 1))
    (habsDiv : ((zx3.natAbs : Int) : Rat) / ((zy3.natAbs : Int) : Rat) *
      (2 : Rat) ^ (xe3.toInt - ye3.toInt) =
      (dyadicVal zx3 xe3.toInt / dyadicVal zy3 ye3.toInt).abs) :
    0 < (zx3.natAbs : Int) ∧ 0 < (zy3.natAbs : Int) * ((2 ^ sh.toNat : Nat) : Int) ∧
    -(2 ^ 60 : Int) ≤ (xe3 - ye3 + sh).toInt ∧ (xe3 - ye3 + sh).toInt ≤ 2 ^ 60 ∧
    ((zx3.natAbs : Int) : Rat) /
      (((zy3.natAbs : Int) * ((2 ^ sh.toNat : Nat) : Int) : Int) : Rat) *
      (2 : Rat) ^ (xe3 - ye3 + sh).toInt =
      (dyadicVal zx3 xe3.toInt / dyadicVal zy3 ye3.toInt).abs := by
  have hshI : sh.toInt = (sh.toNat : Int) :=
    bv64_toInt_eq_toNat_of_lt (by unfold biMaxLimbs at hlt34; omega)
  have hreI : (xe3 - ye3 + sh).toInt = xe3.toInt - ye3.toInt + (sh.toNat : Int) := by
    rw [bv64_toInt_add_small
      (by rw [hre0I, hshI]; unfold arfExpBound biMaxLimbs at *; omega)
      (by rw [hre0I, hshI]; unfold arfExpBound biMaxLimbs at *; omega), hre0I, hshI]
  exact ⟨by omega, Int.mul_pos (by omega) (Int.natCast_pos.mpr (Nat.two_pow_pos _)),
    by rw [hreI]; unfold arfExpBound biMaxLimbs at *; omega,
    by rw [hreI]; unfold arfExpBound biMaxLimbs at *; omega,
    by rw [hreI, oom_div_shift_neg_eq, habsDiv]⟩


private theorem arf_div_finish_oom_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctx poolPtr scrPtr res err rh qS re prec' : BitVec 64} {scrCap : Nat}
    {st6 : PoolState} {zqS : Int} {vediv : Option Rat} {H : Mem 64 → Prop} {m9 : Mem 64}
    (hRoundOom : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrOomSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (h40Le : 40 ≤ scrCap) (hcap58 : scrCap < 2 ^ 58)
    (hwf6 : st6.Wf) (hdenQS : BigInt.Denotes st6 qS zqS)
    (hm9 : (BiPool.At poolPtr st6 ⋆ cell64 scrPtr rh ⋆ MagAt (scrPtr + 8#64) vediv ⋆
      MagSlot (scrPtr + 24#64) ⋆ ArfSlot res ⋆ MagSlot err ⋆
      region (scrPtr + 40#64) (scrCap - 40) ⋆ H) m9)
    (hOk : ∀ st7 vr veSum m11, st7.Wf → st6.Extends st7 →
      (∃ vernd, ArfRatErrCovers (dyadicVal zqS re.toInt) vr vernd ∧
        magLe (magAddOpt vernd vediv) veSum) →
      (region scrPtr scrCap ⋆ BiPool.At poolPtr st7 ⋆ ArfAt st7 res vr ⋆ MagAt err veSum ⋆ H) m11 →
      storeOk m11 i64 (ctx + 8#64) ∧
      storeOk (storeMem m11 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
      Q (1#64, ()) (storeMem (storeMem m11 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)))
    (hFail : ∀ st7 m10, st7.Wf → st6.Extends st7 →
      (region scrPtr scrCap ⋆ BiPool.At poolPtr st7 ⋆ ArfSlot res ⋆ MagSlot err ⋆ H) m10 →
      storeOk m10 i64 (ctx + 8#64) ∧
      storeOk (storeMem m10 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
      Q (0#64, ()) (storeMem (storeMem m10 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap))) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      "arf_set_round_fmpz_err"
      (Arg.var poolPtr, Arg.var res, Arg.var (scrPtr + 24#64),
        Arg.var qS, Arg.var re, Arg.var prec', ()) fun r =>
      .group (sig := [[]]) (fun _ => .cons (fun _ =>
        .let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var ctx, Arg.imm 8, ()) } fun p =>
          .store (Arg.var (t := i64) scrPtr) (Arg.var p.1)
            (.let_ { sig := [i64, i64], code := OpCode.add i64,
                     args := (Arg.var ctx, Arg.imm 16, ()) } fun p =>
              .store (Arg.var (t := i64) (BitVec.ofNat 64 scrCap)) (Arg.var p.1)
                (.ret (Arg.var r.1, ())))) .nil) fun Js =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ne i64 Ty.bool rfl,
                args := (Arg.var r.1, Arg.imm 0, ()) } fun p =>
          .jnz (Arg.var p.1)
            (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
              (Arg.var err, Arg.var (scrPtr + 24#64), Arg.var (scrPtr + 8#64), ()) fun _ =>
              .jump Js.1 ())
            (.jump Js.1 ())) m9 := by
  refine wp_call_spec hRoundOom ?_; dsimp only [vals, Arg.val]
  refine ⟨st6, zqS, _, hwf6, hdenQS, by framecalc using hm9,
    fun ok st7 vr vernd m10 _ hwf7 hExt7 => ?_⟩
  constructor
  · intro h1 hcovRnd hm10; subst h1; dsimp only
    refine wp_join0 (fun m11 => ∃ veSum : Option Rat, magLe (magAddOpt vernd vediv) veSum ∧
        (region scrPtr scrCap ⋆ BiPool.At poolPtr st7 ⋆ ArfAt st7 res vr ⋆
          MagAt err veSum ⋆ H) m11) ?_ ?_; rotate_left
    · intro _ hJ; fbranch _h hne; rotate_left; · exact absurd hne (by decide)
      refine wp_mag_add_at hMagAdd (by framecalc using hm10) fun veSum m11 hleSum hm11 => ?_
      have h1 := oom_magAt_to_slot_sep (by framecalc using hm11 : (MagAt (scrPtr + 8#64) _ ⋆ _) m11)
      have h2 := oom_magAt_to_slot_sep (by framecalc using h1 : (MagAt (scrPtr + 24#64) _ ⋆ _) m11)
      have h3 := oom_div_collapse3 (wR := rh) h40Le hcap58 (by framecalc using h2 :
        (cell64 scrPtr rh ⋆ MagSlot (scrPtr + 8#64) ⋆ MagSlot (scrPtr + 24#64) ⋆
          region (scrPtr + 40#64) (scrCap - 40) ⋆ _) m11)
      wp_unfold; exact hJ m11 ⟨veSum, hleSum, by framecalc using h3⟩
    intro _ m11 ⟨veSum, hleSum, hm11⟩; dsimp only [Blocks.get_here]; wp_unfold
    exact hOk st7 vr veSum m11 hwf7 hExt7 ⟨vernd, hcovRnd, hleSum⟩ hm11
  · intro h0 hm10; subst h0; dsimp only
    refine wp_join0 (fun m11 =>
        (region scrPtr scrCap ⋆ BiPool.At poolPtr st7 ⋆ ArfSlot res ⋆ MagSlot err ⋆ H) m11) ?_ ?_
    rotate_left
    · intro _ hJ; fbranch h0' _h; · exact absurd rfl h0'
      have h1 := oom_magAt_to_slot_sep (by framecalc using hm10 : (MagAt (scrPtr + 8#64) _ ⋆ _) m10)
      have h2 := oom_div_collapse3 (wR := rh) h40Le hcap58 (by framecalc using h1 :
        (cell64 scrPtr rh ⋆ MagSlot (scrPtr + 8#64) ⋆ MagSlot (scrPtr + 24#64) ⋆
          region (scrPtr + 40#64) (scrCap - 40) ⋆ _) m10)
      wp_unfold; exact hJ m10 (by framecalc using h2)
    intro _ m11 hm11; dsimp only [Blocks.get_here]; wp_unfold
    exact hFail st7 m11 hwf7 hExt7 hm11

private theorem arf_div_shift_oom_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {poolPtr ax ay xe ye shBv re0 : BitVec 64} {st2 : PoolState} {zx zy : Int}
    {RF : Mem 64 → Prop} {m5 : Mem 64}
    (hShlOom : Γ.Has "arf_bi_shl" arfBiShlOomSpec)
    (hwf2 : st2.Wf)
    (hdenAx : BigInt.Denotes st2 ax (zx.natAbs : Int))
    (hdenAy : BigInt.Denotes st2 ay (zy.natAbs : Int))
    (hzxNe : zx ≠ 0) (hzyNe : zy ≠ 0)
    (hxlo : -arfExpBound ≤ xe.toInt) (hxhi : xe.toInt ≤ arfExpBound)
    (hylo : -arfExpBound ≤ ye.toInt) (hyhi : ye.toInt ≤ arfExpBound)
    (hre0Eq : re0 = xe - ye) (hre0I : (xe - ye).toInt = xe.toInt - ye.toInt)
    (habsDiv : ((zx.natAbs : Int) : Rat) / ((zy.natAbs : Int) : Rat) *
      (2 : Rat) ^ (xe.toInt - ye.toInt) =
      (dyadicVal zx xe.toInt / dyadicVal zy ye.toInt).abs)
    (hm5 : (BiPool.At poolPtr st2 ⋆ RF) m5)
    {kOk : Tup Val [i64, i64, i64] → Expr Val Cont rs}
    (hOk : ∀ num den re m6, (∃ (st3 : PoolState) (znum zden : Int),
      st3.Wf ∧ st2.Extends st3 ∧
      (num = 0#64 ∨ den = 0#64 ∨
        (BigInt.Denotes st3 num znum ∧ BigInt.Denotes st3 den zden ∧
          0 < znum ∧ 0 < zden ∧ -(2 ^ 60 : Int) ≤ re.toInt ∧ re.toInt ≤ 2 ^ 60 ∧
          (znum : Rat) / (zden : Rat) * (2 : Rat) ^ re.toInt =
            (dyadicVal zx xe.toInt / dyadicVal zy ye.toInt).abs)) ∧
      (BiPool.At poolPtr st3 ⋆ RF) m6) → wp Γ Q X (kOk (num, den, re, ())) m6) :
    wp Γ Q X (.group (sig := [[i64, i64, i64]]) (fun _ => .cons (fun p => kOk p) .nil) fun Js =>
      .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p =>
      .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.sgt i64 Ty.bool rfl,
              args := (Arg.var shBv, Arg.var p.1, ()) } fun p =>
      .jnz (Arg.var p.1)
        (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arf_bi_shl"
          (Arg.var poolPtr, Arg.var ax, Arg.var shBv, ()) fun p =>
          .let_ { sig := [i64, i64], code := OpCode.sub i64,
                  args := (Arg.var re0, Arg.var shBv, ()) } fun p1 =>
          .jump Js.1 (Arg.var p.1, Arg.var ay, Arg.var p1.1, ()))
        (.group (sig := [[i64, i64]])
          (fun _ => .cons (fun p => .jump Js.1 (Arg.var ax, Arg.var p.1, Arg.var p.2.1, ())) .nil)
          fun Js2 =>
            .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p =>
            .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.slt i64 Ty.bool rfl,
                    args := (Arg.var shBv, Arg.var p.1, ()) } fun p =>
            .jnz (Arg.var p.1)
              (.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) } fun p =>
               .let_ { sig := [i64, i64], code := OpCode.sub i64,
                       args := (Arg.var p.1, Arg.var shBv, ()) } fun p =>
               Expr.call (as := [i64, i64, i64]) (bs := [i64]) "arf_bi_shl"
                 (Arg.var poolPtr, Arg.var ay, Arg.var p.1, ()) fun p1 =>
                 .let_ { sig := [i64, i64], code := OpCode.add i64,
                         args := (Arg.var re0, Arg.var p.1, ()) } fun p2 =>
                 .jump Js2.1 (Arg.var p1.1, Arg.var p2.1, ()))
              (.jump Js2.1 (Arg.var ay, Arg.var re0, ())))) m5 := by
  subst hre0Eq
  fjoin_vars (inv := fun num den re m6 => ∃ (st3 : PoolState) (znum zden : Int),
    st3.Wf ∧ st2.Extends st3 ∧
    (num = 0#64 ∨ den = 0#64 ∨
      (BigInt.Denotes st3 num znum ∧ BigInt.Denotes st3 den zden ∧
        0 < znum ∧ 0 < zden ∧ -(2 ^ 60 : Int) ≤ re.toInt ∧ re.toInt ≤ 2 ^ 60 ∧
        (znum : Rat) / (zden : Rat) * (2 : Rat) ^ re.toInt =
          (dyadicVal zx xe.toInt / dyadicVal zy ye.toInt).abs)) ∧
    (BiPool.At poolPtr st3 ⋆ RF) m6)
  · intro h; exact hOk _ _ _ _ h
  fbranch hshPos hshLe0
  · refine wp_call_spec hShlOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, (zx.natAbs : Int), RF, hwf2, hdenAx, hm5,
      fun num st3 m6 hwf3 hExt3 hshLt hnumSpec hm6 => ?_⟩
    dsimp only; wp_unfold
    rcases hnumSpec with rfl | hd
    · exact hJ 0#64 ay _ m6 ⟨st3, 0, 0, hwf3, hExt3, Or.inl rfl, hm6⟩
    · have ⟨hp1, hp2, hlo, hhi, heq⟩ := oom_div_shift_pos_bounds hxlo hxhi hylo hyhi
        hre0I hzxNe hzyNe (hshLt (BigInt.Denotes.ne_zero hd) (by omega)) habsDiv
      exact hJ num ay _ m6 ⟨st3, _, (zy.natAbs : Int), hwf3, hExt3,
        Or.inr (Or.inr ⟨hd, BigInt.Denotes.mono hExt3 hdenAy, hp1, hp2, hlo, hhi, heq⟩), hm6⟩
  refine wp_join_vars2 (fun den re m' => J (ax, den, re, ()) m')
    (fun _ _ _ _ hp => by dsimp only [Blocks.get_here]; wp_unfold; exact hp) ?_
  intro J2 hJ2
  fbranch hshNeg hshZero
  · rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩
    rw [wp_let_sub_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
    dsimp only [lift2, Arg.val]; rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide]
    refine wp_call_spec hShlOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, (zy.natAbs : Int), RF, hwf2, hdenAy, hm5,
      fun den st3 m6 hwf3 hExt3 hshLt hdenSpec hm6 => ?_⟩
    dsimp only; wp_unfold
    rcases hdenSpec with rfl | hd
    · exact hJ2 0#64 _ m6 (hJ ax 0#64 _ m6 ⟨st3, 0, 0, hwf3, hExt3, Or.inr (Or.inl rfl), hm6⟩)
    · have ⟨hp1, hp2, hlo, hhi, heq⟩ := oom_div_shift_neg_bounds hxlo hxhi hylo hyhi
        hre0I hzxNe hzyNe (hshLt (BigInt.Denotes.ne_zero hd) (by omega)) habsDiv
      exact hJ2 den _ m6 (hJ ax den _ m6 ⟨st3, (zx.natAbs : Int), _, hwf3, hExt3,
        Or.inr (Or.inr ⟨BigInt.Denotes.mono hExt3 hdenAx, hd, hp1, hp2, hlo, hhi, heq⟩), hm6⟩)
  · wp_unfold
    exact hJ2 ay (xe - ye) m5 (hJ ax ay (xe - ye) m5 ⟨st2, (zx.natAbs : Int), (zy.natAbs : Int),
      hwf2, PoolState.Extends.refl st2,
      Or.inr (Or.inr ⟨hdenAx, hdenAy, by omega, by omega,
        by rw [hre0I]; unfold arfExpBound at hxlo hxhi hylo hyhi; omega,
        by rw [hre0I]; unfold arfExpBound at hxlo hxhi hylo hyhi; omega,
        by rw [hre0I]; exact habsDiv⟩), hm5⟩)

public section

theorem arf_div_err_oom_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hNan : Γ.Has "arf_nan" arfNanSpec)
    (hPosInf : Γ.Has "arf_pos_inf" arfPosInfSpec)
    (hNegInf : Γ.Has "arf_neg_inf" arfNegInfSpec)
    (hZero : Γ.Has "arf_zero" arfZeroSpec)
    (hIsZero : Γ.Has "arf_is_zero" arfIsZeroReadsSpec)
    (hSgn : Γ.Has "arf_sgn" arfSgnReadsSpec)
    (hMagInf : Γ.Has "mag_inf" magInfSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMagUi2Exp : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hIsNeg : Γ.Has "bi_is_neg" biIsNegSpec)
    (hBiNegOom : Γ.Has "bi_neg" biNegOomSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hShlOom : Γ.Has "arf_bi_shl" arfBiShlOomSpec)
    (hDivModOom : Γ.Has "bi_divmod" biDivModOomSpec)
    (hBiCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hBiAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hRoundOom : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrOomSpec) :
    ∀ xs m Q X, arfDivErrOomSpec xs m Q X → Func.wp Γ arf_div_err.body xs m Q X := by
  rintro ⟨ctx, res, err, x, y, prec, ⟨⟩⟩ m Q X
    ⟨poolPtr, scrPtr, st, scrCap, vx, vy, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arf_div_err, arf_div_err_body]
  obtain ⟨hrx, hry, hmSlot⟩ :=
    arfBinPre_extract (by framecalc using hm : (ArfBinPre st res x y vx vy ⋆ _) m)
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hmSlot : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  obtain ⟨xm, xe, xsp, hwfX, hldx0, hldx1, hldx2⟩ := hrx
  obtain ⟨ym, ye, ysp, hwfY, hldy0, hldy1, hldy2⟩ := hry
  have hrx' : ArfReads st m x vx := ⟨xm, xe, xsp, hwfX, hldx0, hldx1, hldx2⟩
  have hry' : ArfReads st m y vy := ⟨ym, ye, ysp, hwfY, hldy0, hldy1, hldy2⟩
  wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hmU), ?_⟩
  have hdoNan : wp Γ Q X (Expr.call (as := [i64]) (bs := []) "arf_nan" (Arg.var res, ()) fun _ =>
      Expr.call (as := [i64]) (bs := []) "mag_inf" (Arg.var err, ()) fun _ =>
        .ret (Arg.imm 1#64, ())) m := by
    clear hm hmU; fcall! hNan; fcall! hMagInf; wp_unfold
    exact (hQ 1#64 st .nan none _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
      rfl (fun _ _ _ _ _ => arfRatErrCovers_inf _ _) (by framecalc)
  refine wp_join0_same (vx = .nan ∨ vy = .nan)
    (fun _ _ => by dsimp only [Blocks.get_here]; exact hdoNan) ?_
  intro _ hJnan
  refine ⟨xsp, hldx2, ?_⟩
  fbranch hxN _h; · wp_unfold; exact hJnan (Or.inl ((arfWord_wf_nan_iff hwfX).mp hxN))
  refine ⟨ysp, hldy2, ?_⟩
  fbranch hyN _h; · wp_unfold; exact hJnan (Or.inr ((arfWord_wf_nan_iff hwfY).mp hyN))
  refine wp_call_spec hIsZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vy, hwf, hry', ?_⟩; dsimp only
  fbranch hyZ hyNZ; · exact hdoNan
  have hvyNe0 : vy ≠ .finite 0 := fun h0 => by
    rw [h0] at hyNZ; simp only [↓reduceIte] at hyNZ; exact absurd hyNZ (by decide)
  refine wp_join0_same (xsp = 0#64 ∨ ysp = 0#64) ?_ ?_; rotate_left
  · intro _ hJfin; refine ⟨xsp, hldx2, ?_⟩; fbranch hxNF hxF
    · refine ⟨ysp, hldy2, ?_⟩; fbranch _h hyF
      · exact hdoNan
      · wp_unfold; exact hJfin (Or.inr hyF)
    · wp_unfold; exact hJfin (Or.inl hxF)
  intro _ _; dsimp only [Blocks.get_here]
  refine ⟨ysp, hldy2, ?_⟩; fbranch hyNF hyF
  · clear hm hmU; fcall! hZero; fcall! hMagZero; wp_unfold
    refine (hQ 1#64 st (.finite 0) (some 0) _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
      rfl (fun _ _ _ hqy _ => by subst hqy; exact absurd hwfY.1 hyNF) (by framecalc)
  refine ⟨xsp, hldx2, ?_⟩; fbranch hxNF hxF
  · refine wp_call_spec hSgn ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vx, _, hwf, hrx', by framecalc using hmU, ?_⟩; dsimp only
    refine wp_call_spec hSgn ?_; dsimp only [vals, Arg.val]
    refine ⟨st, vy, _, hwf, hry', by framecalc using hmU, ?_⟩; dsimp only
    refine wp_join0 (fun m1 => ∃ vr : ArfVal,
        (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArfAt st res vr ⋆ MagSlot err ⋆
          ArfBinRest st res x y vx vy ⋆ R) m1) ?_ ?_
    · intro _ m1 ⟨vr, hm1⟩; dsimp only [Blocks.get_here]; fcall! hMagInf; wp_unfold
      exact (hQ 1#64 st vr none _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
        rfl (fun _ _ _ _ _ => arfRatErrCovers_inf _ _) (by framecalc)
    intro Ji hJi; fbranch _h1 _h2
    · refine wp_call_spec hPosInf ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ MagSlot err ⋆
          ArfBinRest st res x y vx vy ⋆ R, hwf, by framecalc using hmSlot, fun m1 hm1 => by
        dsimp only; wp_unfold; exact hJi m1 ⟨.posInf, by framecalc using hm1⟩⟩
    · refine wp_call_spec hNegInf ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ MagSlot err ⋆
          ArfBinRest st res x y vx vy ⋆ R, hwf, by framecalc using hmSlot, fun m1 hm1 => by
        dsimp only; wp_unfold; exact hJi m1 ⟨.negInf, by framecalc using hm1⟩⟩
  obtain ⟨qx, rfl⟩ := (arfWord_wf_finite_iff hwfX).mp hxF
  obtain ⟨qy, rfl⟩ := (arfWord_wf_finite_iff hwfY).mp hyF
  obtain ⟨_, zx, hdx, _, hxlo, hxhi, rfl⟩ := hwfX
  obtain ⟨_, zy, hdy, _, hylo, hyhi, rfl⟩ := hwfY
  have hzyNe : zy ≠ 0 := by intro h0; apply hvyNe0; rw [h0, dyadicVal_zero_mant]
  refine ⟨xm, hldx0, ?_⟩; fbranch hx0 hxNz
  · clear hm hmU; have hzx0 : zx = 0 := (BigInt.Denotes.eq_one_iff hdx).mp hx0
    fcall! hZero; fcall! hMagZero; wp_unfold
    refine (hQ 1#64 st (.finite 0) (some 0) _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
      rfl (fun qx' qy' hqx hqy _ => ?_) (by framecalc)
    have hqx' := ArfVal.finite.inj hqx; have hqy' := ArfVal.finite.inj hqy
    subst hqx'; subst hqy'; dsimp only
    rw [hzx0, dyadicVal_zero_mant, Rat.div_def, Rat.zero_mul]
    exact arfRatErrCovers_refl 0
  have hzxNe : zx ≠ 0 := fun h0 => hxNz ((BigInt.Denotes.eq_one_iff hdx).mpr h0)
  fjoin_vars (inv := fun _ m1 => m = m1); rotate_left
  · fbranch _h1 _h2
    · wp_unfold; exact hJ _ m rfl
    · wp_unfold; exact hJ _ m rfl
  rintro rfl
  obtain ⟨_, _, _, hmU0⟩ := arbCtxPtrs_unpack
    (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU0),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU0), ?_⟩
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := poolPtr) (s0 := scrPtr)
    (c0 := scrCap) (R := BiPool.At poolPtr st ⋆ MagSlot err ⋆ ArfBinPre st res x y _ _ ⋆ R)
    (by framecalc using hmU0)
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 8) (by decide) (by decide) (by decide)
    ht0 fun p1 ok1 m1 h1T h1F ht1 => ?_
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 16) (by decide) (by decide)
    (by decide)
    ht1 fun p2 ok2 m2 h2T h2F ht2 => ?_
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 16) (by decide) (by decide)
    (by decide)
    ht2 fun p3 ok3 m3 h3T h3F ht3 => ?_
  refine wp_join0_same (ok3 = false) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap58 ht3
    obtain ⟨h1, h2, hctx⟩ := arbCtxPtrs_restore_hdr hcap58 hscrPos hscrFit (by framecalc using hmF :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
        BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆
        (MagSlot err ⋆ ArfBinPre st res x y _ _ ⋆ R)) m3)
    have hsr := (arfBinPre_extract (by framecalc using hctx :
      (ArfBinPre st res x y _ _ ⋆ _)
        (storeMem (storeMem m3 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
          (BitVec.ofNat 64 scrCap)))).2.2
    exact ⟨h1, h2, (hQ 0#64 st .nan none _ (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl
      (by framecalc using hsr)⟩
  intro _ hJaf
  fbranch hp10 hp1Nz
  · wp_unfold; exact hJaf (by cases ok3; rfl; exact absurd hp10 (h1T (h2T (h3T rfl).1).1).2.2)
  fbranch hp20 hp2Nz
  · wp_unfold; exact hJaf (by cases ok3; rfl; exact absurd hp20 (h2T (h3T rfl).1).2.2)
  fbranch hp30 hp3Nz; · wp_unfold; exact hJaf (by cases ok3; rfl; exact absurd hp30 (h3T rfl).2.2)
  have hok3T : ok3 = true := allocTrack_ok3 h1F h2F h3F hp1Nz hp2Nz hp3Nz
  obtain ⟨hok2T, hp3Eq, _⟩ := h3T hok3T; obtain ⟨hok1T, hp2Eq, _⟩ := h2T hok2T
  obtain ⟨_, hp1Eq, hp1Ne0⟩ := h1T hok1T; obtain ⟨u3, h40Le, hu3Eq, hm3⟩ := ht3
  have hu3 : u3 = 40 := hu3Eq hok3T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hp1Eq
  simp only [Nat.zero_add, Nat.reduceAdd] at hp2Eq hp3Eq
  subst hu3; rcases hp1Eq.symm with rfl; subst hp2Eq; subst hp3Eq
  obtain ⟨wRem, hmSlots0⟩ := oom_div_carve3 (by framecalc using hm3 : (region scrPtr 40 ⋆ _) m3)
  obtain ⟨⟨xm3, xe3, _, hwfX3, hldx0_3, hldx1_3, _⟩, ⟨ym3, ye3, _, hwfY3, hldy0_3, hldy1_3, _⟩,
    hmSlots⟩ := arfBinPre_extract (by framecalc using hmSlots0 : (ArfBinPre st res x y _ _ ⋆ _) m3)
  obtain ⟨_, zx3, hdx3, _, hx3lo, hx3hi, hqx3⟩ := hwfX3
  obtain ⟨_, zy3, hdy3, _, hy3lo, hy3hi, hqy3⟩ := hwfY3
  have hzx3Ne : zx3 ≠ 0 := fun h => hzxNe ((dyadicVal_eq_zero_iff _ _).mp (hqx3.trans
    (by rw [h, dyadicVal_zero_mant])))
  have hzy3Ne : zy3 ≠ 0 := fun h => hzyNe ((dyadicVal_eq_zero_iff _ _).mp (hqy3.trans
    (by rw [h, dyadicVal_zero_mant])))
  clear hm hmU hmU0 hmSlot hm3 hmSlots0 hrx' hry'
  have hfail3 : ∀ {stF : PoolState} {wR : BitVec 64} {mF : Mem 64},
      stF.Wf → st.Extends stF →
      (BiPool.At poolPtr stF ⋆ cell64 scrPtr wR ⋆ MagSlot (scrPtr + 8#64) ⋆
        MagSlot (scrPtr + 24#64) ⋆ ArfSlot res ⋆ MagSlot err ⋆
        ArfBinRest stF res x y (.finite (dyadicVal zx xe.toInt))
          (.finite (dyadicVal zy ye.toInt)) ⋆
        cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 40#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 40)) ⋆
        region (scrPtr + 40#64) (scrCap - 40) ⋆ R) mF →
      storeOk mF i64 (ctx + 8#64) ∧
        storeOk (storeMem mF i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
      Q (0#64, ()) (storeMem (storeMem mF i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := fun {stF} {wR} {mF} hwfF hExtF hmF => by
    have h1 := oom_div_collapse3 (wR := wR) h40Le hcap58 (by framecalc using hmF :
      (cell64 scrPtr wR ⋆ MagSlot (scrPtr + 8#64) ⋆ MagSlot (scrPtr + 24#64) ⋆
        region (scrPtr + 40#64) (scrCap - 40) ⋆ _) mF)
    obtain ⟨hok1, hok2, hctx⟩ := arbCtxPtrs_restore_hdr hcap58 hscrPos hscrFit
      (by framecalc using h1 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 40#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 40)) ⋆ BiPool.At poolPtr stF ⋆
        region scrPtr scrCap ⋆ (ArfSlot res ⋆ MagSlot err ⋆
          ArfBinRest stF res x y (.finite (dyadicVal zx xe.toInt))
            (.finite (dyadicVal zy ye.toInt)) ⋆ R)) mF)
    exact ⟨hok1, hok2, (hQ 0#64 stF .nan none _ (Or.inl rfl) hwfF hExtF).2 rfl
      (by framecalc using hctx)⟩
  rw [wp_load]; dsimp only [Arg.val]; refine ⟨xm3, hldx0_3, ?_⟩
  rw [wp_let_add_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  rw [wp_load]; dsimp only [lift2, Arg.val]; refine ⟨xe3, hldx1_3, ?_⟩
  rw [wp_load]; dsimp only [Arg.val]; refine ⟨ym3, hldy0_3, ?_⟩
  rw [wp_let_add_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  rw [wp_load]; dsimp only [lift2, Arg.val]; refine ⟨ye3, hldy1_3, ?_⟩
  fcall! hIsNeg; fcall! hIsNeg
  rw [wp_let_xor_eq]; dsimp only [lift2, Arg.val]
  let DTail := cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 40#64) ⋆
    cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 40)) ⋆
    region (scrPtr + 40#64) (scrCap - 40) ⋆ R
  fjoin_vars (inv := fun ax m4 => ∃ st1 : PoolState, st1.Wf ∧ st.Extends st1 ∧
    (ax = 0#64 ∨ BigInt.Denotes st1 ax (zx3.natAbs : Int)) ∧
    (BiPool.At poolPtr st1 ⋆ cell64 scrPtr wRem ⋆ MagSlot (scrPtr + 8#64) ⋆
      MagSlot (scrPtr + 24#64) ⋆ ArfSlot res ⋆ MagSlot err ⋆
      ArfBinRest st1 res x y (.finite (dyadicVal zx xe.toInt))
        (.finite (dyadicVal zy ye.toInt)) ⋆ DTail) m4); rotate_left
  · fbranch hxneg hxnn
    · have hzxN : zx3 < 0 := Classical.byContradiction fun h => by simp [h] at hxneg
      refine wp_call_spec hBiNegOom ?_; dsimp only [vals, Arg.val]
      refine ⟨st, zx3, _, hwf, hdx3, by framecalc using hmSlots,
        fun ax st1 m4 hwf1 hExt1 hres hm4 => ?_⟩
      dsimp only; wp_unfold
      have hm4r := sep_mono (P' := ArfBinRest st1 res x y (.finite (dyadicVal zx xe.toInt))
          (.finite (dyadicVal zy ye.toInt))) (fun _ h => ArfBinRest.mono hExt1 h)
        (by framecalc using hm4 : (ArfBinRest st res x y _ _ ⋆ _) m4)
      refine hJ ax m4 ⟨st1, hwf1, hExt1, ?_, by dsimp only [DTail]; framecalc using hm4r⟩
      rcases hres with rfl | hd; · exact Or.inl rfl
      · exact Or.inr (by rw [show (zx3.natAbs : Int) = -zx3 by omega]; exact hd)
    · have hzxNn : 0 ≤ zx3 := Classical.byContradiction fun h => by
        simp [show zx3 < 0 by omega] at hxnn
      wp_unfold; exact hJ xm3 m3 ⟨st, hwf, PoolState.Extends.refl st,
        Or.inr (by rw [show (zx3.natAbs : Int) = zx3 by omega]; exact hdx3),
        by dsimp only [DTail]; framecalc using hmSlots⟩
  rintro ⟨st1, hwf1, hExt1, haxSpec, hm4⟩
  fjoin_vars (inv := fun ay m5 => ∃ st2 : PoolState, st2.Wf ∧ st1.Extends st2 ∧
    (ay = 0#64 ∨ BigInt.Denotes st2 ay (zy3.natAbs : Int)) ∧
    (BiPool.At poolPtr st2 ⋆ cell64 scrPtr wRem ⋆ MagSlot (scrPtr + 8#64) ⋆
      MagSlot (scrPtr + 24#64) ⋆ ArfSlot res ⋆ MagSlot err ⋆
      ArfBinRest st2 res x y (.finite (dyadicVal zx xe.toInt))
        (.finite (dyadicVal zy ye.toInt)) ⋆ DTail) m5); rotate_left
  · fbranch hyneg hynn
    · have hzyN : zy3 < 0 := Classical.byContradiction fun h => by simp [h] at hyneg
      refine wp_call_spec hBiNegOom ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, zy3, _, hwf1, BigInt.Denotes.mono hExt1 hdy3, by framecalc using hm4,
        fun ay st2 m5 hwf2 hExt2 hres hm5 => ?_⟩
      dsimp only; wp_unfold
      have hm5r := arfBinRest_mono_sep hExt2
        (by framecalc using hm5 : (ArfBinRest st1 res x y _ _ ⋆ _) m5)
      refine hJ ay m5 ⟨st2, hwf2, hExt2, ?_, by dsimp only [DTail]; framecalc using hm5r⟩
      rcases hres with rfl | hd; · exact Or.inl rfl
      · exact Or.inr (by rw [show (zy3.natAbs : Int) = -zy3 by omega]; exact hd)
    · have hzyNn : 0 ≤ zy3 := Classical.byContradiction fun h => by
        simp [show zy3 < 0 by omega] at hynn
      wp_unfold; exact hJ ym3 m4 ⟨st1, hwf1, PoolState.Extends.refl st1,
        Or.inr (by rw [show (zy3.natAbs :
          Int) = zy3 by omega]; exact BigInt.Denotes.mono hExt1 hdy3), hm4⟩
  rintro ⟨st2, hwf2, hExt2, haySpec, hm5⟩
  have hExt12 := PoolState.Extends.trans hExt1 hExt2
  refine wp_join0_same (ax = 0#64 ∨ ay = 0#64) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
    exact hfail3 hwf2 hExt12 (by dsimp only [DTail] at hm5; framecalc using hm5)
  intro Joom1 hJoom1
  fbranch hax0 haxNz; · wp_unfold; exact hJoom1 (Or.inl hax0)
  fbranch hay0 hayNz; · wp_unfold; exact hJoom1 (Or.inr hay0)
  have hdenAx := BigInt.Denotes.mono hExt2 (haxSpec.resolve_left haxNz)
  have hdenAy := haySpec.resolve_left hayNz
  fcall! hBitlen; fcall! hBitlen
  rw [wp_let_add_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  rw [wp_let_add_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  rw [wp_let_sub_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  rw [wp_let_sub_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  dsimp only [lift2, Arg.val]
  have hre0I : (xe3 - ye3).toInt = xe3.toInt - ye3.toInt :=
    bv64_toInt_sub_small
      (by unfold arfExpBound at hx3lo hx3hi hy3lo hy3hi; omega)
      (by unfold arfExpBound at hx3lo hx3hi hy3lo hy3hi; omega)
  have habsDiv := dyadicVal_div_abs (zx := zx3) (xe := xe3.toInt) (ye := ye3.toInt) hzy3Ne
  refine arf_div_shift_oom_wp
    (RF := cell64 scrPtr wRem ⋆ MagSlot (scrPtr + 8#64) ⋆ MagSlot (scrPtr + 24#64) ⋆
      ArfSlot res ⋆ MagSlot err ⋆
      ArfBinRest st2 res x y (.finite (dyadicVal zx xe.toInt))
        (.finite (dyadicVal zy ye.toInt)) ⋆ DTail)
    hShlOom hwf2 hdenAx hdenAy hzx3Ne hzy3Ne hx3lo hx3hi hy3lo hy3hi rfl hre0I habsDiv
    (by framecalc using hm5) fun num den re m6 ⟨st3, znum, zden, hwf3, hExt3, hndSpec, hm6a⟩ => ?_
  have hm6 : (BiPool.At poolPtr st3 ⋆ cell64 scrPtr wRem ⋆ MagSlot (scrPtr + 8#64) ⋆
      MagSlot (scrPtr + 24#64) ⋆ ArfSlot res ⋆ MagSlot err ⋆
      ArfBinRest st3 res x y (.finite (dyadicVal zx xe.toInt))
        (.finite (dyadicVal zy ye.toInt)) ⋆ DTail) m6 := by
    have hr := arfBinRest_mono_sep hExt3
      (by framecalc using hm6a : (ArfBinRest st2 res x y _ _ ⋆ _) m6)
    dsimp only [DTail]; framecalc using hr
  have hExt13 := PoolState.Extends.trans hExt12 hExt3
  refine wp_join0_same (num = 0#64 ∨ den = 0#64) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
    exact hfail3 hwf3 hExt13 (by dsimp only [DTail] at hm6; framecalc using hm6)
  intro Joom2 hJoom2
  fbranch hnum0 hnumNz; · wp_unfold; exact hJoom2 (Or.inl hnum0)
  fbranch hden0 hdenNz; · wp_unfold; exact hJoom2 (Or.inr hden0)
  obtain ⟨hdenNum, hdenDen, hnumPos, hdenPos, hreLo, hreHi, hdivAbsEq⟩ :=
    (hndSpec.resolve_left hnumNz).resolve_left hdenNz
  obtain ⟨hokRem, hm6r⟩ := store_cell64 1#64 (by framecalc using hm6 : (cell64 scrPtr wRem ⋆ _) m6)
  rw [wp_store]; dsimp only [Arg.val]; refine ⟨hokRem, ?_⟩
  refine wp_call_spec hDivModOom ?_; dsimp only [vals, Arg.val]
  refine ⟨st3, znum, zden, 1#64, _, hwf3, hdenNum, hdenDen,
    by unfold optCell64; simp only [hp1Ne0, ↓reduceIte]; framecalc using hm6r,
    fun qh rh st4 m7 hwf4 hExt4 hdmSpec hm7 => ?_⟩
  dsimp only; simp only [optCell64, hp1Ne0, ↓reduceIte] at hm7
  have hExt14 := PoolState.Extends.trans hExt13 hExt4
  have hm7r := arfBinRest_mono_sep hExt4
    (by framecalc using hm7 : (ArfBinRest st3 res x y _ _ ⋆ _) m7)
  fbranch hq0 hqNz
  · wp_unfold; exact hfail3 hwf4 hExt14 (by framecalc using hm7r)
  obtain ⟨_, hdenQ, hremImp⟩ := hdmSpec.resolve_left hqNz
  obtain ⟨_, hdenR⟩ := hremImp hp1Ne0
  rw [wp_load]; dsimp only [Arg.val]; refine ⟨rh, loadVal_cell64 (by framecalc using hm7r), ?_⟩
  fjoin_vars (inv := fun qF m8 => ∃ (st5 : PoolState) (zqF : Int) (vediv : Option Rat),
    st5.Wf ∧ st4.Extends st5 ∧ BigInt.Denotes st5 qF zqF ∧
    ArfRatErrCovers (dyadicVal zx3 xe3.toInt / dyadicVal zy3 ye3.toInt).abs
      (.finite (dyadicVal zqF re.toInt)) vediv ∧
    (BiPool.At poolPtr st5 ⋆ cell64 scrPtr rh ⋆ MagAt (scrPtr + 8#64) vediv ⋆
      MagSlot (scrPtr + 24#64) ⋆ ArfSlot res ⋆ MagSlot err ⋆
      ArfBinRest st5 res x y (.finite (dyadicVal zx xe.toInt))
        (.finite (dyadicVal zy ye.toInt)) ⋆ DTail) m8); rotate_left
  · fbranch hr0 hrNz'
    · have hremEq0 : znum.emod zden = 0 := (BigInt.Denotes.eq_one_iff hdenR).mp hr0
      refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
      refine ⟨_, by framecalc using hm7r, fun m8 hm8 => ?_⟩; dsimp only; wp_unfold
      refine hJ qh m8 ⟨st4, znum.ediv zden, some 0, hwf4, PoolState.Extends.refl st4, hdenQ,
        ?_, by dsimp only [DTail]; framecalc using hm8⟩
      rw [← hdivAbsEq, oom_div_exact_rem0 hdenPos hremEq0]; exact arfRatErrCovers_refl _
    refine wp_call_spec hShlOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st4, znum.emod zden, _, hwf4, hdenR, by framecalc using hm7r,
      fun r2 st4a m7a hwf4a hExt4a _ hr2Spec hm7a => ?_⟩
    dsimp only
    have hm7ar := arfBinRest_mono_sep hExt4a
      (by framecalc using hm7a : (ArfBinRest st4 res x y _ _ ⋆ _) m7a)
    fbranch hr20 hr2Nz
    · wp_unfold; exact hfail3 hwf4a (PoolState.Extends.trans hExt14 hExt4a)
        (by framecalc using hm7ar)
    have hdenR2 := hr2Spec.resolve_left hr2Nz
    fjoin_vars (inv := fun q' m7b => ∃ st5 : PoolState, st5.Wf ∧ st4a.Extends st5 ∧
      BigInt.Denotes st5 q'
        (if zden ≤ 2 * znum.emod zden then znum.ediv zden + 1 else znum.ediv zden) ∧
      (BiPool.At poolPtr st5 ⋆ cell64 scrPtr rh ⋆ MagSlot (scrPtr + 8#64) ⋆
        MagSlot (scrPtr + 24#64) ⋆ ArfSlot res ⋆ MagSlot err ⋆
        ArfBinRest st5 res x y (.finite (dyadicVal zx xe.toInt))
          (.finite (dyadicVal zy ye.toInt)) ⋆ DTail) m7b); rotate_left
    · clear hm7a; fcall! hBiCmp
      fbranch hge hlt
      · rw [show (1 : BitVec 64).toNat = 1 from rfl] at hge
        have h2rGe : zden ≤ 2 * znum.emod zden := by
          have hc : ¬ znum.emod zden * 2 < zden := fun h => by
            have := (bv_slt_true_iff _ _).mp
              ((cmpInt64_lt_zero_iff_kit (znum.emod zden * ((2 ^ 1 : Nat) : Int)) zden).mpr
                (by simpa using h))
            rw [bv64_zero_toInt] at this; omega
          omega
        refine wp_call_spec hBiAddOom ?_; dsimp only [vals, Arg.val]
        refine ⟨st4a, znum.ediv zden, 1, _, hwf4a, BigInt.Denotes.mono hExt4a hdenQ,
          BigInt.Denotes.one st4a, by framecalc using hm7ar,
          fun q' st5 m7b hwf5 hExt5 hq'Spec hm7b => ?_⟩
        dsimp only
        have hm7br := arfBinRest_mono_sep hExt5
          (by framecalc using hm7b : (ArfBinRest st4a res x y _ _ ⋆ _) m7b)
        fbranch hq'0 hq'Nz
        · wp_unfold
          exact hfail3 hwf5 (PoolState.Extends.trans hExt14 (PoolState.Extends.trans hExt4a hExt5))
            (by framecalc using hm7br)
        wp_unfold
        exact hJ q' m7b ⟨st5, hwf5, hExt5, by simp [h2rGe]; exact hq'Spec.resolve_left hq'Nz,
          by dsimp only [DTail]; framecalc using hm7br⟩
      · have h2rLt : ¬ zden ≤ 2 * znum.emod zden := by
          have := cmpInt64_toInt_lt_zero hlt; simp at this; omega
        wp_unfold; exact hJ qh m7a ⟨st4a, hwf4a, PoolState.Extends.refl st4a,
          by simp [h2rLt]; exact BigInt.Denotes.mono hExt4a hdenQ,
          by dsimp only [DTail]; framecalc using hm7ar⟩
    rintro ⟨st5, hwf5, hExt5, hdenQ', hm7b⟩
    have hre1I : (re - BitVec.signExtend 64 (1 : BitVec 32)).toInt = re.toInt - 1 := by
      rw [bv64_toInt_sub_small (by rw [bv64_sext32_1_toInt]; omega)
        (by rw [bv64_sext32_1_toInt]; omega), bv64_sext32_1_toInt]
    rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩
    rw [wp_let_sub_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
    dsimp only [lift2, Arg.val]
    refine wp_call_spec hMagUi2Exp ?_; dsimp only [vals, Arg.val]
    refine ⟨_, by framecalc using hm7b, fun veD m7c hleD _ hm7c => ?_⟩; dsimp only; wp_unfold
    refine hJ q' m7c ⟨st5, _, veD, hwf5, PoolState.Extends.trans hExt4a hExt5, hdenQ', ?_,
      by dsimp only [DTail]; framecalc using hm7c⟩
    rw [← hdivAbsEq]
    refine arf_div_round_half hdenPos (Int.mul_ediv_add_emod znum zden).symm
      (Int.emod_nonneg _ (by omega))
      (by have := Int.emod_lt znum (by omega : zden ≠ 0)
          simpa [Int.natAbs_of_nonneg (by omega : 0 ≤ zden)] using this)
      _ rfl re.toInt (by rw [hre1I, show (1 : BitVec 64).toNat = 1 from rfl] at hleD; exact hleD)
  rintro ⟨st5, zqF, vediv, hwf5, hExt5, hdenQF, hcovAbs, hm8⟩
  have hExt15 := PoolState.Extends.trans hExt14 hExt5
  have hrnegIff : (((if zx3 < 0 then 1#64 else 0#64) ^^^ (if zy3 < 0 then 1#64 else 0#64)) ≠
      0#64) ↔ ((zx3 < 0) ≠ (zy3 < 0)) := by
    by_cases hx : zx3 < 0 <;> by_cases hy : zy3 < 0 <;> simp [hx, hy]
  fjoin_vars (inv := fun qS m9 => ∃ (st6 : PoolState) (zqS : Int),
    st6.Wf ∧ st5.Extends st6 ∧
    (qS = 0#64 ∨ (BigInt.Denotes st6 qS zqS ∧
      ArfRatErrCovers (dyadicVal zx3 xe3.toInt / dyadicVal zy3 ye3.toInt)
        (.finite (dyadicVal zqS re.toInt)) vediv)) ∧
    (BiPool.At poolPtr st6 ⋆ cell64 scrPtr rh ⋆ MagAt (scrPtr + 8#64) vediv ⋆
      MagSlot (scrPtr + 24#64) ⋆ ArfSlot res ⋆ MagSlot err ⋆
      ArfBinRest st6 res x y (.finite (dyadicVal zx xe.toInt))
        (.finite (dyadicVal zy ye.toInt)) ⋆ DTail) m9); rotate_left
  · obtain ⟨hdivNeg, hdivPos⟩ := dyadicVal_div_sign_eq (xe := xe3.toInt) (ye :=
      ye3.toInt) hzx3Ne hzy3Ne
    fbranch hrneg hrpos
    · refine wp_call_spec hBiNegOom ?_; dsimp only [vals, Arg.val]
      refine ⟨st5, zqF, _, hwf5, hdenQF, by framecalc using hm8,
        fun qS st6 m9 hwf6 hExt6 hqSSpec hm9 => ?_⟩
      dsimp only; wp_unfold
      have hm9r := arfBinRest_mono_sep hExt6
        (by framecalc using hm9 : (ArfBinRest st5 res x y _ _ ⋆ _) m9)
      refine hJ qS m9 ⟨st6, -zqF, hwf6, hExt6, ?_, by dsimp only [DTail]; framecalc using hm9r⟩
      rcases hqSSpec with rfl | hd; · exact Or.inl rfl
      · right; refine ⟨hd, ?_⟩
        rw [hdivNeg (hrnegIff.mp hrneg), dyadicVal_neg]; exact arfRatErrCovers_neg hcovAbs
    · wp_unfold
      refine hJ qF m8 ⟨st5, zqF, hwf5, PoolState.Extends.refl st5, Or.inr ⟨hdenQF, ?_⟩, hm8⟩
      have hsame : (zx3 < 0) ↔ (zy3 < 0) := by
        have hnot : ¬ ((zx3 < 0) ≠ (zy3 < 0)) := fun h => absurd hrpos (hrnegIff.mpr h)
        exact ⟨fun hx => Classical.byContradiction fun hy => hnot (fun heq => hy (heq.mp hx)),
               fun hy => Classical.byContradiction fun hx => hnot (fun heq => hx (heq.mpr hy))⟩
      rwa [hdivPos hsame]
  rintro ⟨st6, zqS, hwf6, hExt6, hqSSpec, hm9⟩
  have hExt16 := PoolState.Extends.trans hExt15 hExt6
  fbranch hqS0 hqSNz
  · have h1 := oom_magAt_to_slot_sep (by framecalc using hm9 : (MagAt (scrPtr + 8#64) _ ⋆ _) m9)
    wp_unfold; exact hfail3 hwf6 hExt16 (by framecalc using h1)
  obtain ⟨hdenQS, hcovSign⟩ := hqSSpec.resolve_left hqSNz
  refine arf_div_finish_oom_wp (vediv := vediv)
    (H := ArfBinRest st6 res x y (.finite (dyadicVal zx xe.toInt))
      (.finite (dyadicVal zy ye.toInt)) ⋆ cell64 ctx poolPtr ⋆
      cell64 (ctx + 8#64) (scrPtr + 40#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 40)) ⋆ R)
    hRoundOom hMagAdd h40Le hcap58 hwf6 hdenQS
    (by dsimp only [DTail] at hm9; framecalc using hm9)
    (fun st7 vr veSum m11 hwf7 hExt7 ⟨vernd, hcovRnd, hleSum⟩ hm11 => by
      have hm11r := arfBinRest_mono_sep hExt7
        (by framecalc using hm11 : (ArfBinRest st6 res x y _ _ ⋆ _) m11)
      obtain ⟨hok1, hok2, hctxF⟩ := arbCtxPtrs_restore_hdr hcap58 hscrPos hscrFit
        (by framecalc using hm11r :
        (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 40#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 40)) ⋆ BiPool.At poolPtr st7 ⋆
          region scrPtr scrCap ⋆ (ArfAt st7 res vr ⋆ MagAt err veSum ⋆
            ArfBinRest st7 res x y (.finite (dyadicVal zx xe.toInt))
              (.finite (dyadicVal zy ye.toInt)) ⋆ R)) m11)
      refine ⟨hok1, hok2, (hQ 1#64 st7 vr veSum _ (Or.inr rfl) hwf7
        (PoolState.Extends.trans hExt16 hExt7)).1 rfl (fun qx' qy' hqx hqy _ => ?_)
        (by framecalc using hctxF)⟩
      have hqx' := ArfVal.finite.inj hqx; have hqy' := ArfVal.finite.inj hqy
      subst hqx'; subst hqy'; dsimp only; rw [hqx3, hqy3]
      exact arfRatErrCovers_chain2 hcovSign hcovRnd hleSum)
    (fun st7 m10 hwf7 hExt7 hm10 => by
      have hm10r := arfBinRest_mono_sep hExt7
        (by framecalc using hm10 : (ArfBinRest st6 res x y _ _ ⋆ _) m10)
      obtain ⟨hok1, hok2, hctxF⟩ := arbCtxPtrs_restore_hdr hcap58 hscrPos hscrFit
        (by framecalc using hm10r :
        (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 40#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 40)) ⋆ BiPool.At poolPtr st7 ⋆
          region scrPtr scrCap ⋆ (ArfSlot res ⋆ MagSlot err ⋆
            ArfBinRest st7 res x y (.finite (dyadicVal zx xe.toInt))
              (.finite (dyadicVal zy ye.toInt)) ⋆ R)) m10)
      exact ⟨hok1, hok2, (hQ 0#64 st7 .nan none _ (Or.inl rfl) hwf7
        (PoolState.Extends.trans hExt16 hExt7)).2 rfl (by framecalc using hctxF)⟩)

theorem arf_set_fmpq_err_oom_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (_hNan : Γ.Has "arf_nan" arfNanSpec)
    (_hMagInf : Γ.Has "mag_inf" magInfSpec)
    (hSetFmpz : Γ.Has "arf_set_fmpz" arfSetFmpzSpec)
    (hDivOom : Γ.Has "arf_div_err" arfDivErrOomSpec) :
    ∀ xs m Q X, arfSetFmpqErrOomSpec xs m Q X → Func.wp Γ arf_set_fmpq_err.body xs m Q X := by
  rintro ⟨ctx, res, err, qPtr, prec, ⟨⟩⟩ m Q X
    ⟨poolPtr, scrPtr, st, scrCap, q, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arf_set_fmpq_err, arf_set_fmpq_err_body]
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  obtain ⟨m1, m2, hu, hd, ⟨hn, hdv, hmQ, hdn, hdd⟩, hmR⟩ :=
    sep_iff.mp (by framecalc using hmU : (BigRat.AtRat st qPtr q ⋆ _) m)
  have hmU' : ((cell64 qPtr hn ⋆ cell64 (qPtr + 8#64) hdv) ⋆ (cell64 ctx poolPtr ⋆
      cell64 (ctx + 8#64) scrPtr ⋆ cell64 (ctx + 16#64) (BitVec.ofNat 64 scrCap) ⋆
      BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆ ArfSlot res ⋆ MagSlot err ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hmQ, by framecalc using hmR⟩
  have hdenNe1 : hdv ≠ 1#64 := fun h => by
    have hz : (q.den : Int) = 0 := (BigInt.Denotes.eq_one_iff hdd).mp h
    have := q.den_pos; omega
  let qPair := cell64 qPtr hn ⋆ cell64 (qPtr + 8#64) hdv
  have hrepackQ : ∀ {stF : PoolState} {P : Mem 64 → Prop} {mF : Mem 64}, st.Extends stF →
      (qPair ⋆ P) mF → (BigRat.AtRat stF qPtr q ⋆ P) mF := fun hExtF hmF => by
    obtain ⟨ma, mb, hua, hda, hma, hmb⟩ := sep_iff.mp hmF
    exact sep_iff.mpr ⟨ma, mb, hua, hda, ⟨hn, hdv, hma, BigInt.Denotes.mono hExtF hdn,
      BigInt.Denotes.mono hExtF hdd⟩, hmb⟩
  wp_unfold; refine ⟨hdv, loadVal_cell64 (by framecalc using hmU'), ?_⟩
  fbranch hd1 _h; · exact absurd hd1 hdenNe1
  refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU'),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU'), ?_⟩
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := poolPtr) (s0 := scrPtr)
    (c0 := scrCap) (R := BiPool.At poolPtr st ⋆ ArfSlot res ⋆ MagSlot err ⋆ qPair ⋆ R)
    (by dsimp only [qPair]; framecalc using hmU')
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 24) (by decide) (by decide)
    (by decide)
    ht0 fun pa ok1 mA h1T h1F ht1 => ?_
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 24) (by decide) (by decide)
    (by decide)
    ht1 fun pb ok2 mB h2T h2F ht2 => ?_
  refine wp_join0_same (ok2 = false) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap58 ht2
    obtain ⟨h1, h2, hctx⟩ := arbCtxPtrs_restore_hdr hcap58 hscrPos hscrFit (by framecalc using hmF :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
        BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆ (ArfSlot res ⋆ MagSlot err ⋆ qPair ⋆ R)) mB)
    have hqP := hrepackQ (PoolState.Extends.refl st) (by framecalc using hctx :
      (qPair ⋆ _) (storeMem (storeMem mB i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)))
    exact ⟨h1, h2, (hQ 0#64 st .nan none _ (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl
      (by framecalc using hqP)⟩
  intro Jf hJf
  fbranch ha0 haNz
  · wp_unfold; exact hJf (by cases ok2; rfl; exact absurd ha0 (h1T (h2T rfl).1).2.2)
  fbranch hb0 hbNz; · wp_unfold; exact hJf (by cases ok2; rfl; exact absurd hb0 (h2T rfl).2.2)
  have hok2T : ok2 = true := by
    cases h2 : ok2
    · exfalso; rcases h2F h2 with h1 | h0; rotate_left; exact hbNz h0
      rcases h1F h1 with h0 | h0; cases h0; exact haNz h0
    · rfl
  obtain ⟨hok1T, hbEq, _⟩ := h2T hok2T; obtain ⟨_, haEq, _⟩ := h1T hok1T
  obtain ⟨u2, h48Le, hu2Eq, hmB⟩ := ht2; have hu2 : u2 = 48 := hu2Eq hok2T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at haEq
  simp only [Nat.zero_add] at hbEq
  subst hu2; rcases haEq.symm with rfl; subst hbEq
  have hsp48 : region scrPtr 48 = (region scrPtr 24 ⋆ region (scrPtr + 24#64) 24) :=
    region_split (a := scrPtr) (n1 := 24) (n2 := 24) (by decide)
  rw [hsp48] at hmB
  have h1 := sep_mono (P' := ArfSlot scrPtr) (fun _ h => region24_to_arfSlot h)
    (by framecalc using hmB : (region scrPtr 24 ⋆ _) mB)
  have h2 := sep_mono (P' := ArfSlot (scrPtr + 24#64)) (fun _ h => region24_to_arfSlot h)
    (by framecalc using h1 : (region (scrPtr + 24#64) 24 ⋆ _) mB)
  refine wp_join0_same False ?_ ?_; · intro _ hf; exact hf.elim
  intro _ _
  wp_unfold; refine ⟨hn, loadVal_cell64 (by framecalc using h2), ?_⟩
  refine wp_call_spec hSetFmpz ?_; dsimp only [vals, Arg.val]
  refine ⟨st, q.num, _, hwf, hdn, by framecalc using h2, fun mC _ hmC => ?_⟩
  dsimp only; fbranch h0 _h; · exact absurd h0 (by decide)
  wp_unfold; refine ⟨hdv, loadVal_cell64 (by framecalc using hmC), ?_⟩
  refine wp_call_spec hSetFmpz ?_; dsimp only [vals, Arg.val]
  refine ⟨st, (q.den : Int), _, hwf, hdd, by framecalc using hmC, fun mD _ hmD => ?_⟩
  dsimp only; fbranch h0 _h; · exact absurd h0 (by decide)
  obtain ⟨hcap2, hpos2, hfit2⟩ := arb_ctxPtrs_sub_bounds hcap58 hscrPos hscrFit h48Le
  have hctxD := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by dsimp only [qPair]; framecalc using hmD :
    (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 48#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 48)) ⋆ BiPool.At poolPtr st ⋆
      region (scrPtr + 48#64) (scrCap - 48) ⋆
      (ArfAt st scrPtr (.finite (q.num : Rat)) ⋆
        ArfAt st (scrPtr + 24#64) (.finite ((q.den : Int) : Rat)) ⋆
        ArfSlot res ⋆ MagSlot err ⋆ qPair ⋆ R)) mD)
  have hne1 : res ≠ scrPtr := fun h => by
    subst h
    obtain ⟨w0, _, _, hu⟩ := arfSlot_unpack (by framecalc using hctxD : (ArfSlot res ⋆ _) mD)
    obtain ⟨_, _, _, _, hv⟩ := arfAt_unpack (by framecalc using hu : (ArfAt st res _ ⋆ _) mD)
    exact oom_cell64_disjoint (by framecalc using hv : (cell64 res _ ⋆ cell64 res _ ⋆ _) mD)
  have hne2 : res ≠ scrPtr + 24#64 := fun h => by
    subst h
    obtain ⟨w0, _, _, hu⟩ := arfSlot_unpack
      (by framecalc using hctxD : (ArfSlot (scrPtr + 24#64) ⋆ _) mD)
    obtain ⟨_, _, _, _, hv⟩ := arfAt_unpack
      (by framecalc using hu : (ArfAt st (scrPtr + 24#64) _ ⋆ _) mD)
    exact oom_cell64_disjoint
      (by framecalc using hv : (cell64 (scrPtr + 24#64) _ ⋆ cell64 (scrPtr + 24#64) _ ⋆ _) mD)
  have hne3 : scrPtr ≠ scrPtr + 24#64 := fun h => by
    have h0 := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
      Nat.mod_eq_of_lt (by omega)] at h0
    omega
  have hbinPre : (ArfBinPre st res scrPtr (scrPtr + 24#64) (.finite (q.num : Rat))
      (.finite ((q.den : Int) : Rat)) ⋆
      ArbCtxPtrs ctx poolPtr st (scrPtr + 48#64) (scrCap - 48) ⋆ MagSlot err ⋆ qPair ⋆ R) mD := by
    unfold ArfBinPre; simp only [hne1, hne2, hne3, ↓reduceIte]; framecalc using hctxD
  refine wp_call_spec hDivOom ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 48#64, st, scrCap - 48, .finite (q.num : Rat),
    .finite ((q.den : Int) : Rat), qPair ⋆ R, hwf, by framecalc using hbinPre,
    fun rc stF vr er mE _ hwfF hExtF => ?_⟩
  have hrest : ∀ {P : Mem 64 → Prop} {mX : Mem 64},
      (ArbCtxPtrs ctx poolPtr stF (scrPtr + 48#64) (scrCap - 48) ⋆
        ArfBinRest stF res scrPtr (scrPtr + 24#64) (.finite (q.num : Rat))
          (.finite ((q.den : Int) : Rat)) ⋆ qPair ⋆ P) mX →
      storeOk mX i64 (ctx + 8#64) ∧
        storeOk (storeMem mX i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
      (ArbCtxPtrs ctx poolPtr stF scrPtr scrCap ⋆ BigRat.AtRat stF qPtr q ⋆ P)
        (storeMem (storeMem mX i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
          (BitVec.ofNat 64 scrCap)) := fun {P} {mX} hmX => by
    unfold ArfBinRest at hmX; simp only [hne1, hne2, hne3, ↓reduceIte] at hmX
    have h1 := arfAt_to_region24_sep (by framecalc using hmX : (ArfAt stF scrPtr _ ⋆ _) mX)
    have h2 := arfAt_to_region24_sep (by framecalc using h1 : (ArfAt stF (scrPtr + 24#64) _ ⋆ _) mX)
    have hM := region_merge_eq (a := scrPtr) (n1 := 24) (n2 := 24) (n := 48) (by decide) (by omega)
    have h3 : ((region scrPtr 24 ⋆ region (scrPtr + 24#64) 24) ⋆
        (ArbCtxPtrs ctx poolPtr stF (scrPtr + 48#64) (scrCap - 48) ⋆ qPair ⋆ P)) mX := by
      dsimp only [qPair]; framecalc using h2
    rw [hM] at h3
    obtain ⟨hok1, hok2, hctxF⟩ :=
      arbCtxPtrs_restore_after_sub (sz := 48) hcap58 hscrPos hscrFit h48Le (by framecalc using h3 :
        (ArbCtxPtrs ctx poolPtr stF (scrPtr + 48#64) (scrCap - 48) ⋆ region scrPtr 48 ⋆ (qPair ⋆
          P)) mX)
    have hqP := hrepackQ hExtF (by framecalc using hctxF :
      (qPair ⋆ _) (storeMem (storeMem mX i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)))
    exact ⟨hok1, hok2, by framecalc using hqP⟩
  constructor
  · intro h1 hcov hmE; subst h1; dsimp only
    obtain ⟨hok1, hok2, hmFin⟩ := hrest (mX := mE) (P := ArfAt stF res vr ⋆ MagAt err er ⋆ R)
      (by framecalc using hmE)
    wp_unfold
    refine ⟨hok1, hok2, (hQ 1#64 stF vr er _ (Or.inr rfl) hwfF hExtF).1 rfl ?_
      (by framecalc using hmFin)⟩
    have hdNe : ((q.den : Int) : Rat) ≠ 0 := by
      rw [Rat.intCast_natCast]; exact Rat.ne_of_gt (Rat.natCast_pos.mpr q.den_pos)
    have h1 := hcov (q.num : Rat) ((q.den : Int) : Rat) rfl rfl hdNe
    dsimp only at h1; rwa [Rat.intCast_natCast, rat_num_div_den] at h1
  · intro h0 hmE; subst h0; dsimp only
    obtain ⟨hok1, hok2, hmFin⟩ := hrest (mX := mE) (P := ArfSlot res ⋆ MagSlot err ⋆ R)
      (by framecalc using hmE)
    wp_unfold; exact ⟨hok1, hok2, (hQ 0#64 stF vr er _ (Or.inl rfl) hwfF hExtF).2 rfl
      (by framecalc using hmFin)⟩

theorem arf_sqrt_err_oom_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hNan : Γ.Has "arf_nan" arfNanSpec)
    (hPosInf : Γ.Has "arf_pos_inf" arfPosInfSpec)
    (hZero : Γ.Has "arf_zero" arfZeroSpec)
    (hSgn : Γ.Has "arf_sgn" arfSgnReadsSpec)
    (hMagInf : Γ.Has "mag_inf" magInfSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hMagUi2Exp : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hBitlen : Γ.Has "arf_bi_bitlen" arfBiBitlenSpec)
    (hShlOom : Γ.Has "arf_bi_shl" arfBiShlOomSpec)
    (hDivModOom : Γ.Has "bi_divmod" biDivModOomSpec)
    (hBiAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hShrOom : Γ.Has "arf_bi_shr_rnd" arfBiShrRndOomSpec)
    (hBiCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hBiMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hRoundOom : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrOomSpec) :
    ∀ xs m Q X, arfSqrtErrOomSpec xs m Q X → Func.wp Γ arf_sqrt_err.body xs m Q X := by
  rintro ⟨ctx, res, err, x, prec, ⟨⟩⟩ m Q X
    ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, arf_sqrt_err, arf_sqrt_err_body]
  obtain ⟨hrx, hmSlot⟩ :=
    arfUnaryPre_extract (by framecalc using hm : (ArfUnaryPre st res x vx ⋆ _) m)
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hmSlot : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  obtain ⟨xm, xe, xsp, hwfX, hldx0, hldx1, hldx2⟩ := hrx
  have hrx' : ArfReads st m x vx := ⟨xm, xe, xsp, hwfX, hldx0, hldx1, hldx2⟩
  wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine wp_join0_same (vx = .nan ∨ arfSgnVal vx < 0) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; clear hm hmU; fcall! hNan; fcall! hMagInf; wp_unfold
    exact (hQ 1#64 st .nan none _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
      rfl (fun _ _ _ => trivial) (by framecalc)
  intro Jnan hJnan
  refine ⟨xsp, hldx2, ?_⟩
  fbranch hxN hxNN; · wp_unfold; exact hJnan (Or.inl ((arfWord_wf_nan_iff hwfX).mp hxN))
  refine wp_call_spec hSgn ?_; dsimp only [vals, Arg.val]
  refine ⟨st, vx, _, hwf, hrx', by framecalc using hmU, ?_⟩; dsimp only
  have hsxI : (BitVec.ofInt 64 (arfSgnVal vx)).toInt = arfSgnVal vx := by
    cases vx with
    | finite q =>
      dsimp only [arfSgnVal]
      by_cases h1 : q < 0
      · simp only [h1, ↓reduceIte]; decide
      · simp only [h1, ↓reduceIte]; by_cases h2 : 0 < q <;> simp only [h2, ↓reduceIte] <;> decide
    | posInf => decide | negInf => decide | nan => decide
  fbranch hsLt hsGe; · rw [hsxI] at hsLt; wp_unfold; exact hJnan (Or.inr hsLt)
  rw [hsxI] at hsGe
  refine ⟨xsp, hldx2, ?_⟩; fbranch hxPI hxNPI
  · cases vx with
    | posInf =>
      clear hm hmU; fcall! hPosInf; fcall! hMagInf; wp_unfold
      exact (hQ 1#64 st .posInf none _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
        rfl (fun _ h => nomatch h) (by framecalc)
    | finite _ => exact absurd (hxPI.symm.trans hwfX.1) (by decide)
    | negInf => exact absurd (hxPI.symm.trans hwfX.1) (by decide)
    | nan => exact absurd (hxPI.symm.trans hwfX.1) (by decide)
  obtain ⟨q, rfl⟩ : ∃ q, vx = .finite q := by
    cases vx with
    | finite q => exact ⟨q, rfl⟩ | posInf => exact absurd hwfX.1 hxNPI
    | negInf => simp [arfSgnVal] at hsGe | nan => exact absurd hwfX.1 hxNN
  obtain ⟨_, z, hden, _, helo, hehi, rfl⟩ := hwfX
  refine ⟨xm, hldx0, ?_⟩; fbranch hx0 hxNz
  · clear hm hmU; have hz0 : z = 0 := (BigInt.Denotes.eq_one_iff hden).mp hx0
    fcall! hZero; fcall! hMagZero; wp_unfold
    refine (hQ 1#64 st (.finite 0) (some 0) _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
      rfl (fun q' hq _ => ?_) (by framecalc)
    cases hq; rw [hz0, dyadicVal_zero_mant, cSqrt_zero_eq]
    exact ⟨Rat.le_refl,
      by rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]; exact CReal.le_refl _,
      by rw [Rat.add_zero]; exact CReal.le_refl _⟩
  have hzNe : z ≠ 0 := fun h0 => hxNz ((BigInt.Denotes.eq_one_iff hden).mpr h0)
  have hzPos : 0 < z := by
    by_cases h : z < 0
    · have := (dyadicVal_lt_zero_iff z xe.toInt).mpr h; simp [arfSgnVal, this] at hsGe
    · omega
  fjoin_vars (inv := fun _ m1 => m = m1); rotate_left
  · fbranch _h1 _h2
    · wp_unfold; exact hJ _ m rfl
    · wp_unfold; exact hJ _ m rfl
  rintro rfl
  obtain ⟨_, _, _, hmU0⟩ := arbCtxPtrs_unpack
    (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  rw [wp_let_add_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  rw [wp_load]; dsimp only [lift2, Arg.val]
  refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU0), ?_⟩
  rw [wp_let_add_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  rw [wp_load]; dsimp only [lift2, Arg.val]
  refine ⟨BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU0), ?_⟩
  have ht0 := allocTrack_init (m := m) (ctx := ctx) (poolPtr := poolPtr) (s0 := scrPtr)
    (c0 := scrCap) (R := BiPool.At poolPtr st ⋆ MagSlot err ⋆ ArfUnaryPre st res x _ ⋆ R)
    (by framecalc using hmU0)
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 16) (by decide) (by decide)
    (by decide)
    ht0 fun p1 ok1 m1 h1T h1F ht1 => ?_
  refine allocTrack_step hAlloc hcap58 hscrPos hscrFit (sz := 16) (by decide) (by decide)
    (by decide)
    ht1 fun p2 ok2 m2 h2T h2F ht2 => ?_
  refine wp_join0_same (ok2 = false) ?_ ?_
  · intro _ _; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨sCur, cCur, hmF⟩ := allocTrack_to_fail hcap58 ht2
    obtain ⟨h1, h2, hctx⟩ := arbCtxPtrs_restore_hdr hcap58 hscrPos hscrFit (by framecalc using hmF :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
        BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆
        (MagSlot err ⋆ ArfUnaryPre st res x _ ⋆ R)) m2)
    have hsr := (arfUnaryPre_extract (by framecalc using hctx :
      (ArfUnaryPre st res x _ ⋆ _)
        (storeMem (storeMem m2 i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
          (BitVec.ofNat 64 scrCap)))).2
    exact ⟨h1, h2, (hQ 0#64 st .nan none _ (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl
      (by framecalc using hsr)⟩
  intro Jaf hJaf
  fbranch hp10 hp1Nz
  · wp_unfold; exact hJaf (by cases ok2; rfl; exact absurd hp10 (h1T (h2T rfl).1).2.2)
  fbranch hp20 hp2Nz; · wp_unfold; exact hJaf (by cases ok2; rfl; exact absurd hp20 (h2T rfl).2.2)
  have hok2T : ok2 = true := by
    cases h2 : ok2
    · exfalso; rcases h2F h2 with h1 | h0; rotate_left; exact hp2Nz h0
      rcases h1F h1 with h0 | h0; cases h0; exact hp1Nz h0
    · rfl
  obtain ⟨hok1T, hp2Eq, _⟩ := h2T hok2T; obtain ⟨_, hp1Eq, _⟩ := h1T hok1T
  obtain ⟨u2, h32Le, hu2Eq, hm2⟩ := ht2; have hu2 : u2 = 32 := hu2Eq hok2T
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hp1Eq
  simp only [Nat.zero_add] at hp2Eq
  subst hu2; rcases hp1Eq.symm with rfl; subst hp2Eq
  have hsp32 : region scrPtr 32 = (region scrPtr 16 ⋆ region (scrPtr + 16#64) 16) :=
    region_split (a := scrPtr) (n1 := 16) (n2 := 16) (by decide)
  rw [hsp32] at hm2
  have h1 := sep_mono (P' := MagSlot scrPtr) (fun _ h => region16_to_magSlot h)
    (by framecalc using hm2 : (region scrPtr 16 ⋆ _) m2)
  have h2 := sep_mono (P' := MagSlot (scrPtr + 16#64)) (fun _ h => region16_to_magSlot h)
    (by framecalc using h1 : (region (scrPtr + 16#64) 16 ⋆ _) m2)
  obtain ⟨⟨xm2, xe2, _, hwfX2, hldx0_2, hldx1_2, _⟩, hmSlots⟩ :=
    arfUnaryPre_extract (by framecalc using h2 : (ArfUnaryPre st res x _ ⋆ _) m2)
  obtain ⟨_, z2, hden2, _, he2lo, he2hi, hq2Eq⟩ := hwfX2
  have hz2Pos : 0 < z2 := by
    have hqPos : 0 < dyadicVal z xe.toInt := (dyadicVal_gt_zero_iff z xe.toInt).mpr hzPos
    rw [hq2Eq] at hqPos; exact (dyadicVal_gt_zero_iff z2 xe2.toInt).mp hqPos
  clear hm hmU hmU0 hmSlot hm2 h1 h2 hrx'
  let STail := cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 32#64) ⋆
    cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 32)) ⋆
    region (scrPtr + 32#64) (scrCap - 32) ⋆ R
  have hfail2 : ∀ {stF : PoolState} {mF : Mem 64}, stF.Wf → st.Extends stF →
      (BiPool.At poolPtr stF ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆
        ArfSlot res ⋆ MagSlot err ⋆ ArfUnaryRest stF res x (.finite (dyadicVal z xe.toInt)) ⋆
          STail) mF →
      storeOk mF i64 (ctx + 8#64) ∧
        storeOk (storeMem mF i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64) ∧
      Q (0#64, ()) (storeMem (storeMem mF i64 (ctx + 8#64) scrPtr) i64 (ctx + 16#64)
        (BitVec.ofNat 64 scrCap)) := fun {stF} {mF} hwfF hExtF hmF => by
    have h1 := oom_sqrt_collapse2 h32Le hcap58 (by dsimp only [STail] at hmF; framecalc using hmF :
      (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ region (scrPtr + 32#64) (scrCap - 32) ⋆ _) mF)
    obtain ⟨hok1, hok2, hctx⟩ := arbCtxPtrs_restore_hdr hcap58 hscrPos hscrFit
      (by framecalc using h1 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 32#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 32)) ⋆ BiPool.At poolPtr stF ⋆
        region scrPtr scrCap ⋆ (ArfSlot res ⋆ MagSlot err ⋆
          ArfUnaryRest stF res x (.finite (dyadicVal z xe.toInt)) ⋆ R)) mF)
    exact ⟨hok1, hok2, (hQ 0#64 stF .nan none _ (Or.inl rfl) hwfF hExtF).2 rfl
      (by framecalc using hctx)⟩
  rw [wp_load]; dsimp only [Arg.val]; refine ⟨xm2, hldx0_2, ?_⟩
  rw [wp_let_add_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  rw [wp_load]; dsimp only [lift2, Arg.val]; refine ⟨xe2, hldx1_2, ?_⟩
  fcall! hBitlen
  rw [wp_let_add_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  rw [wp_let_mul_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  dsimp only [lift2, Arg.val]
  fjoin_vars (inv := fun _ ml => m2 = ml); rotate_left
  · fbranch _h1 _h2
    · wp_unfold; exact hJ _ m2 rfl
    · wp_unfold; exact hJ _ m2 rfl
  rintro rfl
  fjoin_vars (inv := fun sh ml => m2 = ml ∧ (xe2 - sh) &&& 1#64 = 0#64); rotate_left
  · fbranch hodd hev
    · wp_unfold; exact hJ _ m2 ⟨rfl, bv64_sub_add1_even hodd⟩
    · wp_unfold; exact hJ _ m2 ⟨rfl, hev⟩
  rintro ⟨rfl, heven⟩
  let reBv := (xe2 - sh).sdiv (BitVec.signExtend 64 (2 : BitVec 32))
  rw [wp_let_sub_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  rw [wp_let_sext_eq]; refine ⟨by decide, ?_⟩
  dsimp only [lift2, Arg.val]
  rw [wp_let_sdiv_eq]; refine ⟨bv64_sdivDefined_two (xe2 - sh), ?_⟩
  dsimp only [Arg.val]
  refine wp_call_spec hShlOom ?_; dsimp only [vals, Arg.val]
  refine ⟨st, z2, MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ ArfSlot res ⋆ MagSlot err ⋆
      ArfUnaryRest st res x (.finite (dyadicVal z xe.toInt)) ⋆ STail,
    hwf, hden2, by dsimp only [STail]; framecalc using hmSlots,
    fun u st1 m3 hwf1 hExt1 hshLt huSpec hm3 => ?_⟩
  dsimp only
  have hm3r := sep_mono (P' := ArfUnaryRest st1 res x (.finite (dyadicVal z xe.toInt)))
    (fun _ h => ArfUnaryRest.mono hExt1 h)
    (by framecalc using hm3 : (ArfUnaryRest st res x _ ⋆ _) m3)
  fbranch hu0 huNz
  · wp_unfold; exact hfail2 hwf1 hExt1 (by dsimp only [STail]; framecalc using hm3r)
  have hdenU := huSpec.resolve_left huNz
  have hshLt34 : sh.toNat < 64 * (biMaxLimbs + 1) := hshLt huNz (by omega)
  have hshI : sh.toInt = (sh.toNat : Int) :=
    bv64_toInt_eq_toNat_of_lt (by unfold biMaxLimbs at hshLt34; omega)
  have hxeSubI : (xe2 - sh).toInt = xe2.toInt - (sh.toNat : Int) := by
    rw [bv64_toInt_sub_small
      (by rw [hshI]; unfold arfExpBound biMaxLimbs at *; omega)
      (by rw [hshI]; unfold arfExpBound biMaxLimbs at *; omega), hshI]
  have hre2 : 2 * reBv.toInt = xe2.toInt - (sh.toNat : Int) := by
    dsimp only [reBv]; rw [bv64_sext32_2]
    have := bv64_sdiv2_even (a := xe2 - sh)
      (by rw [hxeSubI]; unfold arfExpBound biMaxLimbs at *; omega) heven
    omega
  let zu : Nat := z2.natAbs * 2 ^ sh.toNat
  have hzuEq : (zu : Int) = z2 * ((2 ^ sh.toNat : Nat) : Int) := by
    dsimp only [zu]; rw [Int.natCast_mul, show (z2.natAbs : Int) = z2 by omega]
  have hzuPos : 1 ≤ zu := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have hqEqZu : dyadicVal z xe.toInt = dyadicVal (zu : Int) (2 * reBv.toInt) := by
    rw [hq2Eq, hzuEq, hre2]; exact (dyadicVal_shift_int z2 sh.toNat xe2.toInt).symm
  fcall! hBitlen
  rw [wp_let_add_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  rw [wp_let_lshr_eq]; simp only [Ty.hasFloat, Bool.false_eq_true, ↓reduceIte]
  dsimp only [lift2, Arg.val]
  have hbuLt : natBitLen zu < 2 ^ 34 := by
    have h1 := natBitLen_le_64_mul_biLimbs (zu : Int)
    rw [Int.natAbs_natCast] at h1
    have h2 := BigInt.Denotes.biLimbs_lt_max (hzuEq ▸ hdenU); unfold biMaxLimbs at h2; omega
  have hkN : ((BitVec.ofNat 64 (natBitLen (z2 * ((2 ^ sh.toNat : Nat) : Int)).natAbs) +
      (1 : BitVec 64)) >>> ((1 : BitVec 64).toNat % 64)).toNat = (natBitLen zu + 1) / 2 := by
    have habs : (z2 * ((2 ^ sh.toNat : Nat) : Int)).natAbs = zu := by rw [← hzuEq]; rfl
    rw [habs, show ((1 : BitVec 64).toNat % 64) = 1 from rfl, bv64_shr_toNat_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine wp_call_spec hShlOom ?_; dsimp only [vals, Arg.val]
  refine ⟨st1, 1, _, hwf1, BigInt.Denotes.one st1, by framecalc using hm3r,
    fun s0H st2 m4 hwf2 hExt2 _ hs0Spec hm4 => ?_⟩
  dsimp only
  have hExt12 := PoolState.Extends.trans hExt1 hExt2
  have hm4r := sep_mono (P' := ArfUnaryRest st2 res x (.finite (dyadicVal z xe.toInt)))
    (fun _ h => ArfUnaryRest.mono hExt2 h)
    (by framecalc using hm4 : (ArfUnaryRest st1 res x _ ⋆ _) m4)
  fbranch hs00 hs0Nz
  · wp_unfold; exact hfail2 hwf2 hExt12 (by dsimp only [STail]; framecalc using hm4r)
  have hdenS0 := hs0Spec.resolve_left hs0Nz; rw [hkN, Int.one_mul] at hdenS0
  obtain ⟨hs0Pos, hrLeS0, _⟩ := newton_sqrt_init_bounds hzuPos
  let r := Nat.sqrt zu
  let LpSt := PoolState × BitVec 64 × Nat
  let BrkSt := PoolState × BitVec 64
  let lpInv : LpSt → Mem 64 → Prop := fun ⟨stL, sH, zs⟩ ml =>
    stL.Wf ∧ st2.Extends stL ∧ BigInt.Denotes stL sH (zs : Int) ∧ 1 ≤ zs ∧ r ≤ zs ∧
    (BiPool.At poolPtr stL ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ ArfSlot res ⋆
      MagSlot err ⋆ ArfUnaryRest stL res x (.finite (dyadicVal z xe.toInt)) ⋆ STail) ml
  let brkInv : BrkSt → Mem 64 → Prop := fun ⟨stB, sH⟩ ml =>
    stB.Wf ∧ st2.Extends stB ∧ BigInt.Denotes stB sH (r : Int) ∧
    (BiPool.At poolPtr stB ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ ArfSlot res ⋆
      MagSlot err ⋆ ArfUnaryRest stB res x (.finite (dyadicVal z xe.toInt)) ⋆ STail) ml
  refine wp_while_break_state
    (projBrk := fun b : BrkSt => (b.2, ())) (BrkPost := brkInv)
    (projLp := fun a : LpSt => (a.2.1, ())) (μ := fun a : LpSt => a.2.2) (Inv := lpInv) ?_ ?_ ?_
  · rintro _ ⟨stB, sH⟩ mB ⟨hwfB, hExtB, hdenR, hmB⟩
    dsimp only [Blocks.get_here]
    have hExt1B := PoolState.Extends.trans hExt12 hExtB
    refine wp_call_spec hBiMulOom ?_; dsimp only [vals, Arg.val]
    refine ⟨stB, (r : Int), (r : Int), _, hwfB, hdenR, hdenR, by framecalc using hmB,
      fun sq stC mC hwfC hExtC hsqSpec hmC => ?_⟩
    dsimp only
    have hExt1C := PoolState.Extends.trans hExt1B hExtC
    have hmCr := arfUnaryRest_mono_sep hExtC
      (by framecalc using hmC : (ArfUnaryRest stB res x _ ⋆ _) mC)
    fbranch hsq0 hsqNz
    · wp_unfold; exact hfail2 hwfC hExt1C (by dsimp only [STail]; framecalc using hmCr)
    have hdenSq := hsqSpec.resolve_left hsqNz
    have hdenUC : BigInt.Denotes stC u (zu : Int) := by
      rw [hzuEq]
      exact BigInt.Denotes.mono
        (PoolState.Extends.trans hExt2 (PoolState.Extends.trans hExtB hExtC)) hdenU
    refine wp_join0 (fun mD => ∃ vesq : Option Rat,
        (if r * r = zu then vesq = some 0 else magLe (some (dyadicVal 1 reBv.toInt)) vesq) ∧
        (BiPool.At poolPtr stC ⋆ MagAt scrPtr vesq ⋆ MagSlot (scrPtr + 16#64) ⋆ ArfSlot res ⋆
          MagSlot err ⋆ ArfUnaryRest stC res x (.finite (dyadicVal z xe.toInt)) ⋆ STail) mD) ?_ ?_
    rotate_left
    · intro J hJ
      refine wp_call_spec hBiCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨stC, (r : Int) * (r : Int), (zu : Int), _, hwfC, hdenSq, hdenUC,
        by framecalc using hmCr, ?_⟩
      dsimp only
      fbranch hsqEq hsqNe
      · have heqN : r * r = zu := by have := (cmpInt64_eq_zero_iff_kit _ _).mp hsqEq; omega
        refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
        refine ⟨_, by framecalc using hmCr, fun mD hmD => ?_⟩; dsimp only; wp_unfold
        exact hJ mD ⟨some 0, by simp [heqN], by dsimp only [STail]; framecalc using hmD⟩
      · have hneN : r * r ≠ zu := fun h => hsqNe ((cmpInt64_eq_zero_iff_kit _ _).mpr (by omega))
        refine wp_call_spec hMagUi2Exp ?_; dsimp only [vals, Arg.val]
        refine ⟨_, by framecalc using hmCr, fun vesq mD hleSq _ hmD => ?_⟩; dsimp only; wp_unfold
        refine hJ mD ⟨vesq, by
          simp only [hneN, ↓reduceIte]; dsimp only [reBv]; rw [bv64_sext32_2]
          simpa [show (1#64 : BitVec 64).toNat = 1 from rfl] using hleSq,
          by dsimp only [STail]; framecalc using hmD⟩
    intro _ mD ⟨vesq, hesqSpec, hmD⟩; dsimp only [Blocks.get_here]
    refine wp_call_spec hRoundOom ?_; dsimp only [vals, Arg.val]
    refine ⟨stC, (r : Int), _, hwfC, BigInt.Denotes.mono hExtC hdenR, by framecalc using hmD,
      fun ok stD vr vernd mE _ hwfD hExtD => ?_⟩
    have hExtAll := PoolState.Extends.trans hExt1C hExtD
    constructor
    · intro h1 hcovRnd hmE; subst h1; dsimp only
      have hmEr := arfUnaryRest_mono_sep hExtD
        (by framecalc using hmE : (ArfUnaryRest stC res x _ ⋆ _) mE)
      refine wp_join0 (fun mF => ∃ veSum : Option Rat, magLe (magAddOpt vernd vesq) veSum ∧
          (BiPool.At poolPtr stD ⋆ MagAt scrPtr vesq ⋆ MagAt (scrPtr + 16#64) vernd ⋆
            ArfAt stD res vr ⋆ MagAt err veSum ⋆
            ArfUnaryRest stD res x (.finite (dyadicVal z xe.toInt)) ⋆ STail) mF) ?_ ?_; rotate_left
      · intro _ hJ; fbranch _h hne; rotate_left; · exact absurd hne (by decide)
        refine wp_mag_add_at hMagAdd (by framecalc using hmEr) fun veSum mF hleSum hmF => ?_
        wp_unfold; exact hJ mF ⟨veSum, hleSum, by dsimp only [STail]; framecalc using hmF⟩
      intro _ mF ⟨veSum, hleSum, hmF⟩; dsimp only [Blocks.get_here]
      have h1 := oom_magAt_to_slot_sep (by framecalc using hmF : (MagAt scrPtr _ ⋆ _) mF)
      have h2 := oom_magAt_to_slot_sep (by framecalc using h1 : (MagAt (scrPtr + 16#64) _ ⋆ _) mF)
      have h3 := oom_sqrt_collapse2 h32Le hcap58 (by framecalc using h2 :
        (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ region (scrPtr + 32#64) (scrCap - 32) ⋆ _) mF)
      obtain ⟨hok1, hok2, hctxF⟩ := arbCtxPtrs_restore_hdr hcap58 hscrPos hscrFit
        (by framecalc using h3 :
        (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 32#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 32)) ⋆ BiPool.At poolPtr stD ⋆
          region scrPtr scrCap ⋆ (ArfAt stD res vr ⋆ MagAt err veSum ⋆
            ArfUnaryRest stD res x (.finite (dyadicVal z xe.toInt)) ⋆ R)) mF)
      wp_unfold
      refine ⟨hok1, hok2, (hQ 1#64 stD vr veSum _ (Or.inr rfl) hwfD hExtAll).1 rfl
        (fun q' hq _ => ?_) (by framecalc using hctxF)⟩
      have hq' := ArfVal.finite.inj hq; subst hq'; rw [hqEqZu]
      exact arf_sqrt_real_covers (Nat.sqrt_le zu) (Nat.lt_succ_sqrt zu) hcovRnd hesqSpec hleSum
    · intro h0 hmE; subst h0; dsimp only
      have hmEr := arfUnaryRest_mono_sep hExtD
        (by framecalc using hmE : (ArfUnaryRest stC res x _ ⋆ _) mE)
      refine wp_join0 (fun mF => mF = mE) ?_ ?_; rotate_left
      · intro _ hJ; fbranch h0' _h; · exact absurd rfl h0'
        wp_unfold; exact hJ mE rfl
      intro _ mF rfl; dsimp only [Blocks.get_here]
      have h1 := oom_magAt_to_slot_sep (by framecalc using hmEr : (MagAt scrPtr _ ⋆ _) mF)
      wp_unfold; exact hfail2 hwfD hExtAll (by dsimp only [STail]; framecalc using h1)
  · rintro _ _ ⟨stL, sH, zs⟩ ml hBrk hBack ⟨hwfL, hExtL, hdenS, hzsPos, hrLeZs, hml⟩
    dsimp only [Blocks.get_here]
    rw [wp_jnz]; simp only [Arg.val]; refine ⟨fun _ => ?_, fun hf => by cases hf⟩
    have hExt1L := PoolState.Extends.trans hExt12 hExtL
    have hdenUL : BigInt.Denotes stL u (zu : Int) := by
      rw [hzuEq]; exact BigInt.Denotes.mono (PoolState.Extends.trans hExt2 hExtL) hdenU
    have h0eq : (0 : BitVec 64) = 0#64 := rfl
    refine wp_call_spec hDivModOom ?_; dsimp only [vals, Arg.val]
    refine ⟨stL, (zu : Int), (zs : Int), 0#64, _, hwfL, hdenUL, hdenS,
      by unfold optCell64; simp only [h0eq, ↓reduceIte]; framecalc using hml,
      fun qH _ stL1 mL1 hwfL1 hExtL1 hqSpec hmL1 => ?_⟩
    dsimp only; simp only [optCell64, h0eq, ↓reduceIte] at hmL1
    have hmL1r := arfUnaryRest_mono_sep hExtL1
      (by framecalc using hmL1 : (ArfUnaryRest stL res x _ ⋆ _) mL1)
    fbranch hq0 hqNz
    · wp_unfold; exact hfail2 hwfL1 (PoolState.Extends.trans hExt1L hExtL1)
        (by dsimp only [STail]; framecalc using hmL1r)
    have hdenQ := (hqSpec.resolve_left hqNz).2.1
    refine wp_call_spec hBiAddOom ?_; dsimp only [vals, Arg.val]
    refine ⟨stL1, (zs : Int), (zu : Int).ediv (zs : Int), _, hwfL1,
      BigInt.Denotes.mono hExtL1 hdenS, hdenQ, by framecalc using hmL1r,
      fun sumH stL2 mL2 hwfL2 hExtL2 hsumSpec hmL2 => ?_⟩
    dsimp only
    have hmL2r := arfUnaryRest_mono_sep hExtL2
      (by framecalc using hmL2 : (ArfUnaryRest stL1 res x _ ⋆ _) mL2)
    fbranch hsum0 hsumNz
    · wp_unfold
      exact hfail2 hwfL2 (PoolState.Extends.trans hExt1L (PoolState.Extends.trans hExtL1 hExtL2))
        (by dsimp only [STail]; framecalc using hmL2r)
    have hdenSum := hsumSpec.resolve_left hsumNz
    refine wp_call_spec hShrOom ?_; dsimp only [vals, Arg.val]
    refine ⟨stL2, (zs : Int) + (zu : Int).ediv (zs : Int), _, hwfL2, hdenSum,
      by framecalc using hmL2r,
      fun nxtH _ stL3 mL3 hwfL3 hExtL3 hnxtSpec hmL3 => ?_⟩
    dsimp only
    have hExtS := PoolState.Extends.trans hExtL1 (PoolState.Extends.trans hExtL2 hExtL3)
    have hExtStep := PoolState.Extends.trans hExtL hExtS
    have hmL3r := arfUnaryRest_mono_sep hExtL3
      (by framecalc using hmL3 : (ArfUnaryRest stL2 res x _ ⋆ _) mL3)
    fbranch hnxt0 hnxtNz
    · wp_unfold; exact hfail2 hwfL3 (PoolState.Extends.trans hExt1L hExtS)
        (by dsimp only [STail]; framecalc using hmL3r)
    obtain ⟨znxt, hdenNxt, _, _, _, htdEq, _, _⟩ := hnxtSpec.resolve_left hnxtNz
    have hznxtEq : znxt = (((zs + zu / zs) / 2 : Nat) : Int) := by
      have h1 := htdEq rfl
      have hdivN : (zu : Int).ediv (zs : Int) = ((zu / zs : Nat) : Int) := rfl
      rw [hdivN, show ((2 ^ (1 : BitVec 64).toNat : Nat) : Int) = 2 by decide,
        ← Int.natCast_add, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)] at h1
      exact h1
    rw [hznxtEq] at hdenNxt
    refine wp_call_spec hBiCmp ?_; dsimp only [vals, Arg.val]
    refine ⟨stL3, (((zs + zu / zs) / 2 : Nat) : Int), (zs : Int), _, hwfL3, hdenNxt,
      BigInt.Denotes.mono hExtS hdenS, by framecalc using hmL3r, ?_⟩
    dsimp only
    obtain ⟨hrLeNxt, _, hgeStep⟩ := newton_sqrt_step hzuPos hzsPos
    have hrPos : 1 ≤ r := by
      dsimp only [r]
      by_cases h0 : zu.sqrt = 0
      · have hlt := Nat.lt_succ_sqrt zu; rw [h0] at hlt; simp at hlt; omega
      · omega
    fbranch hge hlt
    · have hgeN : zs ≤ (zs + zu / zs) / 2 := Classical.byContradiction fun h => by
        have := (bv_slt_true_iff _ _).mp
          ((cmpInt64_lt_zero_iff_kit (((zs + zu / zs) / 2 : Nat) : Int) (zs : Int)).mpr (by omega))
        rw [bv64_zero_toInt] at this; omega
      wp_unfold; refine hBrk ⟨stL3, sH⟩ mL3 ⟨hwfL3, hExtStep, by
        dsimp only [r]; rw [← hgeStep hgeN hrLeZs]; exact BigInt.Denotes.mono hExtS hdenS,
        by dsimp only [STail]; framecalc using hmL3r⟩
    · have hltN : (zs + zu / zs) / 2 < zs := by
        have := cmpInt64_toInt_lt_zero hlt; omega
      wp_unfold; exact hBack ⟨stL3, nxtH, (zs + zu / zs) / 2⟩ mL3 hltN
        ⟨hwfL3, hExtStep, hdenNxt, by omega, hrLeNxt, by dsimp only [STail]; framecalc using hmL3r⟩
  · intro _ _ _ hL; wp_unfold
    exact hL ⟨st2, s0H, 2 ^ ((natBitLen zu + 1) / 2)⟩ m4
      ⟨hwf2, PoolState.Extends.refl st2, hdenS0, hs0Pos, hrLeS0,
        by dsimp only [STail]; framecalc using hm4r⟩

/-! ## 3. Closed Dual-Mode Certificates (`flintMagSegCert_pub`, `flintArfOomSegCert`,
  `flintArfOomMod_ok`) -/

/-- Reusable `Γ`-parametric segment certificate for all `30` FLINT `mag` C0 functions. -/
theorem flintMagSegCert_pub : SegCert [] flintMag_fns flintMagSpecs := by
  intro Γ _ hSat
  have hZero : Γ.Has "mag_zero" magZeroSpec :=
    hSat.has (e := ⟨"mag_zero", [i64], [], magZeroSpec, true⟩) (by simp [flintMagSpecs]) (by xfree)
  have hOne : Γ.Has "mag_one" magOneSpec :=
    hSat.has (e := ⟨"mag_one", [i64], [], magOneSpec, true⟩) (by simp [flintMagSpecs]) (by xfree)
  have hInf : Γ.Has "mag_inf" magInfSpec :=
    hSat.has (e := ⟨"mag_inf", [i64], [], magInfSpec, true⟩) (by simp [flintMagSpecs]) (by xfree)
  have hSet : Γ.Has "mag_set" magSetSpec :=
    hSat.has (e := ⟨"mag_set", [i64, i64], [], magSetSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hNormUp : Γ.Has "mag_norm_u64_up" magNormU64UpSpec :=
    hSat.has (e := ⟨"mag_norm_u64_up", [i64, i64, i64], [], magNormU64UpSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hNormDown : Γ.Has "mag_norm_u64_down" magNormU64DownSpec :=
    hSat.has (e := ⟨"mag_norm_u64_down", [i64, i64, i64], [], magNormU64DownSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hSetUi2Exp : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec :=
    hSat.has (e := ⟨"mag_set_ui_2exp_si", [i64, i64, i64], [], magSetUi2ExpSiSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hCmp : Γ.Has "mag_cmp" magCmpSpec :=
    hSat.has (e := ⟨"mag_cmp", [i64, i64], [i64], magCmpSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hAddRaw : Γ.Has "mag_add_raw" magAddRawSpec :=
    hSat.has (e := ⟨"mag_add_raw", [i64, i64, i64, i64, i64], [], magAddRawSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hSubRaw : Γ.Has "mag_sub_lower_raw" magSubLowerRawSpec :=
    hSat.has (e := ⟨"mag_sub_lower_raw", [i64, i64, i64, i64, i64], [],
      magSubLowerRawSpec, true⟩) (by simp [flintMagSpecs]) (by xfree)
  have hMulRaw : Γ.Has "mag_mul_raw" magMulRawSpec :=
    hSat.has (e := ⟨"mag_mul_raw", [i64, i64, i64, i64, i64], [], magMulRawSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hDivRaw : Γ.Has "mag_div_raw" magDivRawSpec :=
    hSat.has (e := ⟨"mag_div_raw", [i64, i64, i64, i64, i64], [], magDivRawSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hIsqrt : Γ.Has "mag_isqrt_ceil" magIsqrtCeilSpec :=
    hSat.has (e := ⟨"mag_isqrt_ceil", [i64], [i64], magIsqrtCeilSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hPowRaw : Γ.Has "mag_pow_ui_raw" magPowUiRawSpec :=
    hSat.has (e := ⟨"mag_pow_ui_raw", [i64, i64, i64, i64], [], magPowUiRawSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  simp only [TableImpl, flintMag_fns, flintMagSpecs]
  exact ⟨⟨⟨rfl, rfl, rfl⟩, mag_zero_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, mag_one_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_inf_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, mag_is_zero_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_is_inf_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, mag_is_finite_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_set_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, mag_norm_u64_up_wp Γ hZero hInf⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_norm_u64_down_wp Γ hZero⟩, ⟨⟨rfl, rfl, rfl⟩, mag_set_ui_wp Γ hNormUp⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_set_ui_2exp_si_wp Γ hZero hInf hNormUp⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_set_ui_lower_wp Γ hNormDown⟩, ⟨⟨rfl, rfl, rfl⟩, mag_cmp_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_max_wp Γ hCmp hSet⟩, ⟨⟨rfl, rfl, rfl⟩, mag_min_wp Γ hCmp hSet⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_mul_2exp_si_wp Γ hZero hInf⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_add_raw_wp Γ hInf hNormUp⟩, ⟨⟨rfl, rfl, rfl⟩, mag_add_wp Γ hAddRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_add_ui_2exp_si_wp Γ hSetUi2Exp hAddRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_sub_lower_raw_wp Γ hZero hInf hNormDown⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_sub_lower_wp Γ hSubRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_mul_raw_wp Γ hZero hInf hNormUp⟩, ⟨⟨rfl, rfl, rfl⟩, mag_mul_wp Γ hMulRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_div_raw_wp Γ hZero hInf hNormUp⟩, ⟨⟨rfl, rfl, rfl⟩, mag_div_wp Γ hDivRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_isqrt_ceil_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_sqrt_wp Γ hZero hInf hIsqrt hNormUp⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_pow_ui_raw_wp Γ hZero hOne hInf hMulRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_pow_ui_wp Γ hPowRaw⟩,
    ⟨⟨rfl, rfl, rfl⟩, mag_geom_series_wp Γ hZero hOne hInf hSubRaw hPowRaw hDivRaw⟩, trivial⟩

/-- Reusable `Γ`-parametric dual-mode (`budgeted ∨ oom/reads/alias`) segment certificate for all
`32` FLINT `arf` C0 functions over `bigNumOomSpecs ++ flintMagSpecs`. -/
theorem flintArfOomSegCert :
    SegCert (bigNumOomSpecs ++ flintMagSpecs) flintArf_fns flintArfOomSpecs := by
  intro Γ hDeps hOwn
  have hBnOom : Γ.Sat bigNumOomSpecs := hDeps.left
  have hMagSat : Γ.Sat flintMagSpecs := hDeps.right
  have hBnSat : Γ.Sat bigNumSpecs := sat_bigNumSpecs_of_oom hBnOom
  have hBiSat : Γ.Sat biSpecs := sat_biSpecs_of_bigNumSpecs hBnSat
  have hArfOrig : Γ.Sat flintArfSpecs := sat_flintArfSpecs_of_oom hOwn
  -- `Std.BigNum` budgeted + OOM capabilities
  have hIsNeg := has_bi_is_neg hBiSat
  have hLimbLen := has_bi_limb_len hBiSat
  have hUnpack := has_bi_unpack_mag hBiSat
  have hPack := has_bi_pack_limbs hBiSat
  have hPackOom := has_bi_pack_limbs_oom hBnOom
  have hFromI64 := has_bi_from_i64 hBiSat
  have hFromI64Oom := has_bi_from_i64_oom hBnOom
  have hBiCmp := has_bi_cmp hBiSat
  have hBiNeg := has_bi_neg hBiSat
  have hBiNegOom := has_bi_neg_oom hBnOom
  have hBiAdd := has_bi_add hBiSat
  have hBiAddOom := has_bi_add_oom hBnOom
  have hBiMul := has_bi_mul hBiSat
  have hBiMulOom := has_bi_mul_oom hBnOom
  have hDivMod := has_bi_divmod hBiSat
  have hDivModOom := has_bi_divmod_oom hBnOom
  -- `Mag` capabilities
  have hMagZero : Γ.Has "mag_zero" magZeroSpec :=
    hMagSat.has (e := ⟨"mag_zero", [i64], [], magZeroSpec, true⟩) (by simp [flintMagSpecs])
      (by xfree)
  have hMagInf : Γ.Has "mag_inf" magInfSpec :=
    hMagSat.has (e := ⟨"mag_inf", [i64], [], magInfSpec, true⟩) (by simp [flintMagSpecs]) (by xfree)
  have hMagUi2Exp : Γ.Has "mag_set_ui_2exp_si" magSetUi2ExpSiSpec :=
    hMagSat.has (e := ⟨"mag_set_ui_2exp_si", [i64, i64, i64], [], magSetUi2ExpSiSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  have hMagAdd : Γ.Has "mag_add" magAddSpec :=
    hMagSat.has (e := ⟨"mag_add", [i64, i64, i64], [], magAddSpec, true⟩)
      (by simp [flintMagSpecs]) (by xfree)
  -- `Arf` original capabilities
  have hArf : ∀ {n as bs S}, ⟨n, as, bs, S, false⟩ ∈ flintArfSpecs → Γ.Has n S :=
    fun hm => hArfOrig.has_of_noExit_false hm rfl
  have hAlloc := has_arb_ctx_alloc hOwn
  have hBitlen := has_arf_bi_bitlen hOwn
  have hTop64 := has_arf_bi_top64 hOwn
  have hShl : Γ.Has "arf_bi_shl" arfBiShlSpec := hArf (by simp [flintArfSpecs])
  have hShr : Γ.Has "arf_bi_shr_rnd" arfBiShrRndSpec := hArf (by simp [flintArfSpecs])
  have hShlOom := has_arf_bi_shl_oom hOwn
  have hShrOom := has_arf_bi_shr_rnd_oom hOwn
  have hZero := has_arf_zero hOwn
  have hPosInf := has_arf_pos_inf hOwn
  have hNegInf := has_arf_neg_inf hOwn
  have hNan := has_arf_nan hOwn
  have hIsZero : Γ.Has "arf_is_zero" arfIsZeroSpec := hArf (by simp [flintArfSpecs])
  have hIsZeroR := has_arf_is_zero_reads hOwn
  have hSgn : Γ.Has "arf_sgn" arfSgnSpec := hArf (by simp [flintArfSpecs])
  have hSgnR := has_arf_sgn_reads hOwn
  have hSet : Γ.Has "arf_set" arfSetSpec := hArf (by simp [flintArfSpecs])
  have hSetA := has_arf_set_alias hOwn
  have hNeg : Γ.Has "arf_neg" arfNegSpec := hArf (by simp [flintArfSpecs])
  have hNegOom := has_arf_neg_oom hOwn
  have hSetFmpz := has_arf_set_fmpz hOwn
  have hRound : Γ.Has "arf_set_round_fmpz_err" arfSetRoundFmpzErrSpec := hArf
    (by simp [flintArfSpecs])
  have hRoundOom := has_arf_set_round_fmpz_err_oom hOwn
  have hGetMag : Γ.Has "arf_get_mag" arfGetMagSpec := hArf (by simp [flintArfSpecs])
  have hGetMagR := has_arf_get_mag_reads hOwn
  have hAddErr : Γ.Has "arf_add_err" arfAddErrSpec := hArf (by simp [flintArfSpecs])
  have hAddErrOom := has_arf_add_err_oom hOwn
  have hDivErr : Γ.Has "arf_div_err" arfDivErrSpec := hArf (by simp [flintArfSpecs])
  have hDivErrOom := has_arf_div_err_oom hOwn
  simp only [TableImpl, flintArf_fns, flintArfOomSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, arb_ctx_alloc_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, arf_bi_bitlen_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, arf_bi_top64_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or (arf_bi_shl_wp Γ hLimbLen hUnpack hPack)
      (arf_bi_shl_oom_wp Γ hLimbLen hUnpack hPackOom)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or (arf_bi_shr_rnd_wp Γ hLimbLen hUnpack hPack)
      (arf_bi_shr_rnd_oom_wp Γ hLimbLen hUnpack hPackOom)⟩,
    ⟨⟨rfl, rfl, rfl⟩, arf_zero_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, arf_one_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, arf_pos_inf_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, arf_neg_inf_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, arf_nan_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or (arf_is_zero_wp Γ) (arf_is_zero_reads_wp Γ)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or (arf_is_finite_wp Γ) (arf_is_finite_reads_wp Γ)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or (arf_is_nan_wp Γ) (arf_is_nan_reads_wp Γ)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or (arf_sgn_wp Γ hIsNeg) (arf_sgn_reads_wp Γ hIsNeg)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or (arf_set_wp Γ) (arf_set_alias_wp Γ)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or (arf_neg_wp Γ hNegInf hPosInf hNan hZero hBiNeg)
      (arf_neg_oom_wp Γ hNegInf hPosInf hNan hZero hBiNegOom)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or (arf_abs_wp Γ hPosInf hNan hZero hIsNeg hBiNeg)
      (arf_abs_oom_wp Γ hPosInf hNan hZero hIsNeg hBiNegOom)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or (arf_set_si_wp Γ hZero hFromI64)
      (arf_set_si_oom_wp Γ hZero hFromI64Oom)⟩,
    ⟨⟨rfl, rfl, rfl⟩, arf_set_fmpz_wp Γ hZero⟩,
    ⟨⟨rfl, rfl, rfl⟩, arf_set_fmpz_2exp_wp Γ hZero hIsNeg hNegInf hPosInf⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or
      (arf_set_round_fmpz_err_wp Γ hZero hNegInf hPosInf hMagZero hMagInf hMagUi2Exp hIsNeg
        hBitlen hShr)
      (arf_set_round_fmpz_err_oom_wp Γ hZero hNegInf hPosInf hMagZero hMagInf hMagUi2Exp hIsNeg
        hBitlen hShrOom)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or (arf_cmp_wp Γ hSgn hBitlen hShl hBiCmp)
      (arf_cmp_oom_wp Γ hSgnR hBitlen hShlOom hBiCmp)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or (arf_get_mag_wp Γ hMagInf hMagZero hBitlen hTop64)
      (arf_get_mag_reads_wp Γ hMagInf hMagZero hBitlen hTop64)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or (arf_get_mag_lower_wp Γ hMagZero hMagInf hBitlen hTop64)
      (arf_get_mag_lower_reads_wp Γ hMagZero hMagInf hBitlen hTop64)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or (arf_cmp_abs_mag_wp Γ hBitlen hTop64)
      (arf_cmp_abs_mag_reads_wp Γ hBitlen hTop64)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or (arf_get_si_floor_wp Γ hIsNeg hBitlen hShr)
      (arf_get_si_floor_oom_wp Γ hIsNeg hBitlen hShrOom)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or
      (arf_add_err_wp Γ hAlloc hNan hSet hMagInf hMagAdd hRound hBitlen hGetMag hShl hBiAdd)
      (arf_add_err_oom_wp Γ hAlloc hNan hSetA hMagInf hMagAdd hRoundOom hBitlen hGetMagR hShlOom
        hBiAddOom)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or (arf_sub_err_wp Γ hAlloc hNeg hAddErr)
      (arf_sub_err_oom_wp Γ hAlloc hNegOom hAddErrOom)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or
      (arf_mul_err_wp Γ hNan hPosInf hNegInf hZero hMagInf hMagZero hSgn hBiMul hRound)
      (arf_mul_err_oom_wp Γ hNan hPosInf hNegInf hZero hMagInf hMagZero hSgnR hBiMulOom hRoundOom)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or
      (arf_div_err_wp Γ hAlloc hNan hPosInf hNegInf hZero hIsZero hSgn hMagInf hMagZero hMagUi2Exp
        hMagAdd hIsNeg hBiNeg hBitlen hShl hDivMod hBiCmp hBiAdd hRound)
      (arf_div_err_oom_wp Γ hAlloc hNan hPosInf hNegInf hZero hIsZeroR hSgnR hMagInf hMagZero
        hMagUi2Exp hMagAdd hIsNeg hBiNegOom hBitlen hShlOom hDivModOom hBiCmp hBiAddOom hRoundOom)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or (arf_set_fmpq_err_wp Γ hAlloc hNan hMagInf hSetFmpz hDivErr)
      (arf_set_fmpq_err_oom_wp Γ hAlloc hNan hMagInf hSetFmpz hDivErrOom)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or
      (arf_sqrt_err_wp Γ hAlloc hNan hPosInf hZero hSgn hMagInf hMagZero hMagUi2Exp hMagAdd
        hBitlen hShl hDivMod hBiAdd hShr hBiCmp hBiMul hRound)
      (arf_sqrt_err_oom_wp Γ hAlloc hNan hPosInf hZero hSgnR hMagInf hMagZero hMagUi2Exp hMagAdd
        hBitlen hShlOom hDivModOom hBiAddOom hShrOom hBiCmp hBiMulOom hRoundOom)⟩,
    trivial⟩

theorem flintMag_allFns_wf_pub : AllFns Fn.Wf flintMag_fns := by
  simp only [flintMag_fns, AllFns]
  exact ⟨mag_zero_wf, mag_one_wf, mag_inf_wf, mag_is_zero_wf, mag_is_inf_wf, mag_is_finite_wf,
    mag_set_wf, mag_norm_u64_up_wf, mag_norm_u64_down_wf, mag_set_ui_wf, mag_set_ui_2exp_si_wf,
    mag_set_ui_lower_wf, mag_cmp_wf, mag_max_wf, mag_min_wf, mag_mul_2exp_si_wf, mag_add_raw_wf,
    mag_add_wf, mag_add_ui_2exp_si_wf, mag_sub_lower_raw_wf, mag_sub_lower_wf, mag_mul_raw_wf,
    mag_mul_wf, mag_div_raw_wf, mag_div_wf, mag_isqrt_ceil_wf, mag_sqrt_wf, mag_pow_ui_raw_wf,
    mag_pow_ui_wf, mag_geom_series_wf, trivial⟩

theorem flintArf_allFns_wf_pub : AllFns Fn.Wf flintArf_fns := by
  simp only [flintArf_fns, AllFns]
  exact ⟨arb_ctx_alloc_wf, arf_bi_bitlen_wf, arf_bi_top64_wf, arf_bi_shl_wf, arf_bi_shr_rnd_wf,
    arf_zero_wf, arf_one_wf, arf_pos_inf_wf, arf_neg_inf_wf, arf_nan_wf, arf_is_zero_wf,
    arf_is_finite_wf, arf_is_nan_wf, arf_sgn_wf, arf_set_wf, arf_neg_wf, arf_abs_wf,
    arf_set_si_wf, arf_set_fmpz_wf, arf_set_fmpz_2exp_wf, arf_set_round_fmpz_err_wf, arf_cmp_wf,
    arf_get_mag_wf, arf_get_mag_lower_wf, arf_cmp_abs_mag_wf, arf_get_si_floor_wf,
    arf_add_err_wf, arf_sub_err_wf, arf_mul_err_wf, arf_div_err_wf, arf_set_fmpq_err_wf,
    arf_sqrt_err_wf, trivial⟩

private theorem flintArfOomMod_checkAcyclicTrie : flintArfMod.checkAcyclicTrie = true := by decide

private theorem flintArfOomSpecs_names :
    (bigNumOomSpecs ++ flintMagSpecs ++ flintArfOomSpecs).map SpecEntry.name =
      flintArfMod.fns.map Fn.name := rfl

/-- Closed dual-mode FrameCalc soundness for all `106` functions in `flintArfMod`
(`44` `BigNumOom` + `30` `Mag` + `32` `ArfOom`, `<= std3`, `0` externs, `0` exits, acyclic). -/
theorem flintArfOomMod_ok : ModuleOk flintArfOomEnv flintArfMod := by
  refine ModuleOk.ofCanonicalTrie flintArfOomMod_checkAcyclicTrie
    (AllFns.append (AllFns.append bigNumMod_allFns_wf flintMag_allFns_wf_pub)
      flintArf_allFns_wf_pub)
    flintArfOomSpecs_names (fun Γ hSat => ?_)
  have hBn : Γ.Sat bigNumOomSpecs := (hSat.left).left
  have hMag : Γ.Sat flintMagSpecs := (hSat.left).right
  have hArf : Γ.Sat flintArfOomSpecs := hSat.right
  have hBnImpl := bigNumOomSegCert Γ (Env.Sat.nil Γ) hBn
  have hMagImpl := flintMagSegCert_pub Γ (Env.Sat.nil Γ) hMag
  have hArfImpl := flintArfOomSegCert Γ hSat.left hArf
  change TableImpl Γ ((bigNumMod.fns ++ flintMag_fns) ++ flintArf_fns)
    ((bigNumOomSpecs ++ flintMagSpecs) ++ flintArfOomSpecs)
  refine TableImpl.append (TableImpl.append hBnImpl rfl hMagImpl) ?_ hArfImpl
  decide

#assert_std3 flintArfOomSegCert
#assert_std3 flintArfOomMod_ok

end

end LeanQbe.T.Examples.Flint.Proofs
