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
public import LeanQbe.T.Examples.Flint.Proofs.ArbTransMath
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
# FrameCalc WP Proofs for `arb_atan_small`, `arb_atan`, & `arb_const_pi` (`3` Fns)
(`Proofs/ArbTransAtan.lean`)

`Γ`-parametric FrameCalc WP soundness (`set_option framecalc.check true`, `<= std3`, `0` `sorry`)
for `arb_atan_small`, `arb_atan`, and `arb_const_pi`.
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

/-! ## Shared Transcendental Spatial & Ball-Inclusion Helpers -/

@[expose] public section

/-- Exposed contiguous array of `n` writable 16-byte `mag_t` slots starting at `p`. -/
def arbTrans_magSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => MagSlot p ⋆ arbTrans_magSlots (p + 16#64) n

/-- Exposed contiguous array of `n` writable 40-byte `arb_t` slots starting at `p`. -/
def arbTrans_arbSlots (p : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | n + 1 => ArbSlot p ⋆ arbTrans_arbSlots (p + 40#64) n

end

public section

theorem arbTrans_sep_cell64_disjoint {p v1 v2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v1 ⋆ cell64 p v2 ⋆ R) m) : False := by
  have hm' : ((cell64 p v1 ⋆ cell64 p v2) ⋆ R) m := by framecalc using h
  obtain ⟨m12, _, _, _, h12, _⟩ := sep_iff.mp hm'
  obtain ⟨m1, m2, _, hd12, h1, h2⟩ := sep_iff.mp h12
  have hp1 : p ∈ m1 := by
    rw [← h1, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  have hp2 : p ∈ m2 := by
    rw [← h2, mem_At_iff]; exact ⟨0, by simp [Int.toBytes_length], by simp⟩
  exact eq_empty_iff_forall_not_mem.mp hd12 p
    (by rw [inter_eq, mem_inter_iff]; exact ⟨hp1, hp2⟩)

theorem arbTrans_arbAt_to_slot_sep {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p v ⋆ R) m) : (ArbSlot p ⋆ R) m :=
  sep_mono (P' := ArbSlot p) (fun _ h => arb_at_to_slot h) hm

theorem arbTrans_magAt_to_slot_sep {p : BitVec 64} {v : Option Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (MagAt p v ⋆ R) m) : (MagSlot p ⋆ R) m :=
  sep_mono (P' := MagSlot p) (fun _ h => magAt_to_slot h) hm

theorem arbTrans_arfAt_to_slot_sep {st : PoolState} {p : BitVec 64} {v : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArfAt st p v ⋆ R) m) : (ArfSlot p ⋆ R) m :=
  sep_mono (P' := ArfSlot p) (fun _ h => arfAt_to_slot h) hm

theorem arbTrans_arbAt_mono_sep {st st' : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st') (hm : (ArbAt st p v ⋆ R) m) :
    (ArbAt st' p v ⋆ R) m :=
  sep_mono (P' := ArbAt st' p v) (fun _ h => ArbAt.mono hExt h) hm

theorem arbTrans_arbUnaryRest_mono_sep {st st' : PoolState} {res x : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (ArbUnaryRest st res x v ⋆ R) m) : (ArbUnaryRest st' res x v ⋆ R) m :=
  sep_mono (P' := ArbUnaryRest st' res x v) (fun _ h => ArbUnaryRest.mono hExt h) hm

theorem arbTrans_arbUnaryRest_disj_sep {st : PoolState} {res x : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hne : res ≠ x) (hm : (ArbUnaryRest st res x v ⋆ R) m) :
    (ArbAt st x v ⋆ R) m := by
  unfold ArbUnaryRest at hm; simp only [hne, ↓reduceIte] at hm; exact hm

theorem arbTrans_arbUnaryRest_eq_sep {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbUnaryRest st p p v ⋆ R) m) : R m := by
  unfold ArbUnaryRest at hm; simp only [↓reduceIte] at hm; framecalc using hm

private abbrev toArbSlot := @arbTrans_arbAt_to_slot_sep
private abbrev toMagSlot := @arbTrans_magAt_to_slot_sep
private abbrev monoArb := @arbTrans_arbAt_mono_sep
private abbrev monoRest := @arbTrans_arbUnaryRest_mono_sep
private abbrev restDisj := @arbTrans_arbUnaryRest_disj_sep
private abbrev restEq := @arbTrans_arbUnaryRest_eq_sep

theorem arbTrans_arbBinRest_disj_sep {st : PoolState} {res x y : BitVec 64} {vx vy : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (h1 : res ≠ x) (h2 : res ≠ y) (h3 : x ≠ y)
    (hm : (ArbBinRest st res x y vx vy ⋆ R) m) : (ArbAt st x vx ⋆ ArbAt st y vy ⋆ R) m := by
  unfold ArbBinRest at hm; simp only [h1, h2, h3, ↓reduceIte] at hm; framecalc using hm

theorem arbTrans_arbBinRest_self_disj_sep {st : PoolState} {res x : BitVec 64} {vx : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hne : res ≠ x)
    (hm : (ArbBinRest st res x x vx vx ⋆ R) m) : (ArbAt st x vx ⋆ R) m := by
  unfold ArbBinRest at hm; simp only [hne, ↓reduceIte] at hm; framecalc using hm

theorem arbTrans_arbBinPre_self_disj_sep {st : PoolState} {res x : BitVec 64} {vx : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hne : res ≠ x)
    (hm : (ArbSlot res ⋆ ArbAt st x vx ⋆ R) m) : (ArbBinPre st res x x vx vx ⋆ R) m := by
  unfold ArbBinPre; simp only [hne, ↓reduceIte]
  obtain ⟨ma, mb, hu, hd, hma, hmb⟩ :=
    sep_iff.mp (by framecalc using hm : ((ArbSlot res ⋆ ArbAt st x vx) ⋆ R) m)
  exact sep_iff.mpr ⟨ma, mb, hu, hd, ⟨trivial, hma⟩, hmb⟩

theorem arbTrans_arbBinRest_self_left_sep {st : PoolState} {res y : BitVec 64} {vx vy : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hne : res ≠ y)
    (hm : (ArbBinRest st res res y vx vy ⋆ R) m) : (ArbAt st y vy ⋆ R) m := by
  unfold ArbBinRest at hm; simp only [↓reduceIte, hne] at hm; framecalc using hm

theorem arbTrans_arbBinRest_self_right_sep {st : PoolState} {res x : BitVec 64} {vx vy : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hne : res ≠ x)
    (hm : (ArbBinRest st res x res vx vy ⋆ R) m) : (ArbAt st x vx ⋆ R) m := by
  unfold ArbBinRest at hm; simp only [hne, ↓reduceIte] at hm; framecalc using hm

private abbrev binDisj := @arbTrans_arbBinRest_disj_sep
private abbrev binLeft := @arbTrans_arbBinRest_self_left_sep
private abbrev binRight := @arbTrans_arbBinRest_self_right_sep

theorem arbTrans_region_to_magSlots_sep : ∀ (n : Nat) {p : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64}, n * 16 < 2 ^ 64 → (region p (n * 16) ⋆ R) m → (arbTrans_magSlots p n ⋆ R) m
  | 0, _, _, _, _, hm => by simpa [arbTrans_magSlots, region_zero] using hm
  | n + 1, p, R, m, hlt, hm => by
    rw [show (n + 1) * 16 = 16 + n * 16 by omega, region_split (by omega)] at hm
    have h1 := sep_mono (P' := MagSlot p) (fun _ => region16_to_magSlot)
      (by framecalc using hm : (region p 16 ⋆ _) m)
    have h2 := arbTrans_region_to_magSlots_sep n (by omega)
      (by framecalc using h1 : (region (p + 16#64) (n * 16) ⋆ _) m)
    unfold arbTrans_magSlots; framecalc using h2

theorem arbTrans_magSlots_to_region_sep : ∀ (n : Nat) {p : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64}, n * 16 < 2 ^ 64 → (arbTrans_magSlots p n ⋆ R) m → (region p (n * 16) ⋆ R) m
  | 0, _, _, _, _, hm => by simpa [arbTrans_magSlots, region_zero] using hm
  | n + 1, p, R, m, hlt, hm => by
    unfold arbTrans_magSlots at hm
    have h1 := sep_mono (P' := region p 16) (fun _ => magSlot_to_region16)
      (by framecalc using hm : (MagSlot p ⋆ _) m)
    have h2 := arbTrans_magSlots_to_region_sep n (by omega)
      (by framecalc using h1 : (arbTrans_magSlots (p + 16#64) n ⋆ _) m)
    rw [show (n + 1) * 16 = 16 + n * 16 by omega, region_split (by omega)]; framecalc using h2

theorem arbTrans_region_to_arbSlots_sep : ∀ (n : Nat) {p : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64}, n * 40 < 2 ^ 64 → (region p (n * 40) ⋆ R) m → (arbTrans_arbSlots p n ⋆ R) m
  | 0, _, _, _, _, hm => by simpa [arbTrans_arbSlots, region_zero] using hm
  | n + 1, p, R, m, hlt, hm => by
    rw [show (n + 1) * 40 = 40 + n * 40 by omega, region_split (by omega)] at hm
    have h1 := sep_mono (P' := ArbSlot p) (fun _ => arb_region40_to_slot)
      (by framecalc using hm : (region p 40 ⋆ _) m)
    have h2 := arbTrans_region_to_arbSlots_sep n (by omega)
      (by framecalc using h1 : (region (p + 40#64) (n * 40) ⋆ _) m)
    unfold arbTrans_arbSlots; framecalc using h2

theorem arbTrans_arbSlots_to_region_sep : ∀ (n : Nat) {p : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64}, n * 40 < 2 ^ 64 → (arbTrans_arbSlots p n ⋆ R) m → (region p (n * 40) ⋆ R) m
  | 0, _, _, _, _, hm => by simpa [arbTrans_arbSlots, region_zero] using hm
  | n + 1, p, R, m, hlt, hm => by
    unfold arbTrans_arbSlots at hm
    have h1 := sep_mono (P' := region p 40) (fun _ => arb_slot_to_region40)
      (by framecalc using hm : (ArbSlot p ⋆ _) m)
    have h2 := arbTrans_arbSlots_to_region_sep n (by omega)
      (by framecalc using h1 : (arbTrans_arbSlots (p + 40#64) n ⋆ _) m)
    rw [show (n + 1) * 40 = 40 + n * 40 by omega, region_split (by omega)]; framecalc using h2

theorem arbTrans_rat_abs_mul (x y : Rat) : (x * y).abs = x.abs * y.abs := by
  by_cases h1 : 0 ≤ x <;> by_cases h2 : 0 ≤ y
  · rw [Rat.abs_of_nonneg h1, Rat.abs_of_nonneg h2, Rat.abs_of_nonneg (Rat.mul_nonneg h1 h2)]
  · have hm : x * y ≤ 0 := by have := Rat.mul_nonneg h1 (show 0 ≤ -y by grind); grind
    rw [Rat.abs_of_nonpos hm, Rat.abs_of_nonneg h1, Rat.abs_of_nonpos (x := y) (by grind)]; grind
  · have hm : x * y ≤ 0 := by have := Rat.mul_nonneg (show 0 ≤ -x by grind) h2; grind
    rw [Rat.abs_of_nonpos hm, Rat.abs_of_nonpos (x := x) (by grind), Rat.abs_of_nonneg h2]; grind
  · have hm : 0 ≤ x * y := by
      have := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -y by grind); grind
    rw [Rat.abs_of_nonneg hm, Rat.abs_of_nonpos (x := x) (by grind),
      Rat.abs_of_nonpos (x := y) (by grind)]; grind

theorem arbTrans_rat_abs_pow (a : Rat) : ∀ n : Nat, (a ^ n).abs = a.abs ^ n
  | 0 => by simp [Rat.pow_zero]; decide
  | n + 1 => by rw [Rat.pow_succ, Rat.pow_succ, arbTrans_rat_abs_mul, arbTrans_rat_abs_pow a n]

theorem arbTrans_creal_add_sub (a b : CReal) : a + (b - a) = b := by grind

theorem magWord_val_nonneg_opt {p : BitVec 64} {v : Option Rat} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (MagAt p v ⋆ R) m) : ∀ q, v = some q → 0 ≤ q := by
  intro q hq
  obtain ⟨man, exp, hwf, hval, _, _⟩ := MagReads.load_pair (MagReads.of_magAt hm)
  exact magVal_nonneg hwf (hval.trans hq)

theorem wp_mag_add_reads {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {z x y : BitVec 64} {vx vy : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hMagAdd : Γ.Has "mag_add" magAddSpec) (hx : MagReads m x vx) (hy : MagReads m y vy)
    (hm : (MagSlot z ⋆ R) m) {k : Tup Val [] → Expr Val Cont rs}
    (hK : ∀ vz m', magLe (magAddOpt vx vy) vz → (MagAt z vz ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
      (Arg.var z, Arg.var x, Arg.var y, ()) k) m := by
  obtain ⟨xm, xe, hwfx, hvalx, hldx0, hldx1⟩ := MagReads.load_pair hx
  obtain ⟨ym, ye, hwfy, hvaly, hldy0, hldy1⟩ := MagReads.load_pair hy
  refine wp_call_spec hMagAdd ?_; dsimp only [vals, Arg.val]
  exact ⟨xm, xe, ym, ye, R, hldx0, hldx1, hldy0, hldy1, hwfx, hwfy, hm,
    fun vz m' hle hm' => hK vz m' (by rwa [hvalx, hvaly] at hle) hm'⟩

theorem wp_mag_mul_reads {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {z x y : BitVec 64} {vx vy : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hMagMul : Γ.Has "mag_mul" magMulSpec) (hx : MagReads m x vx) (hy : MagReads m y vy)
    (hm : (MagSlot z ⋆ R) m) {k : Tup Val [] → Expr Val Cont rs}
    (hK : ∀ vz m', magLe (magMulOpt vx vy) vz → (MagAt z vz ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_mul"
      (Arg.var z, Arg.var x, Arg.var y, ()) k) m := by
  obtain ⟨xm, xe, hwfx, hvalx, hldx0, hldx1⟩ := MagReads.load_pair hx
  obtain ⟨ym, ye, hwfy, hvaly, hldy0, hldy1⟩ := MagReads.load_pair hy
  refine wp_call_spec hMagMul ?_; dsimp only [vals, Arg.val]
  exact ⟨xm, xe, ym, ye, R, hldx0, hldx1, hldy0, hldy1, hwfx, hwfy, hm,
    fun vz m' hle hm' => hK vz m' (by rwa [hvalx, hvaly] at hle) hm'⟩

theorem wp_mag_div_reads {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {z x y : BitVec 64} {vx vy : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hMagDiv : Γ.Has "mag_div" magDivSpec) (hx : MagReads m x vx) (hy : MagReads m y vy)
    (hm : (MagSlot z ⋆ R) m) {k : Tup Val [] → Expr Val Cont rs}
    (hK : ∀ vz m', magLe (magDivOpt vx vy) vz → (MagAt z vz ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_div"
      (Arg.var z, Arg.var x, Arg.var y, ()) k) m := by
  obtain ⟨xm, xe, hwfx, hvalx, hldx0, hldx1⟩ := MagReads.load_pair hx
  obtain ⟨ym, ye, hwfy, hvaly, hldy0, hldy1⟩ := MagReads.load_pair hy
  refine wp_call_spec hMagDiv ?_; dsimp only [vals, Arg.val]
  exact ⟨xm, xe, ym, ye, R, hldx0, hldx1, hldy0, hldy1, hwfx, hwfy, hm,
    fun vz m' hle hm' => hK vz m' (by rwa [hvalx, hvaly] at hle) hm'⟩

theorem arbTrans_ctx_alloc_one_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctx poolPtr scrPtr : BitVec 64} {st : PoolState} {scrCap sz : Nat}
    {aSz : Arg Val i64} {R : Mem 64 → Prop} {m : Mem 64}
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (haSz : aSz.val = BitVec.ofNat 64 sz)
    (hszPos : 0 < sz) (hszMod : sz % 8 = 0) (hszLt : sz < 2 ^ 58)
    (hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hFail : ∀ m1, (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ R) m1 →
      wp Γ Q X (k (0#64, ())) m1)
    (hOk : ∀ m1, scrCap < 2 ^ 58 → 0 < scrPtr.toNat → scrPtr.toNat + scrCap < 2 ^ 64 →
      sz ≤ scrCap → scrPtr ≠ 0#64 →
      (ArbCtxPtrs ctx poolPtr st (scrPtr + BitVec.ofNat 64 sz) (scrCap - sz) ⋆
        region scrPtr sz ⋆ R) m1 → wp Γ Q X (k (scrPtr, ())) m1) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc"
      (Arg.var ctx, aSz, ()) k) m := by
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ := arbCtxPtrs_unpack hm
  have halEq : (let req := if (BitVec.ofNat 64 sz).toNat = 0 then 8
      else (BitVec.ofNat 64 sz).toNat
      ((req + 7) / 8) * 8) = sz := by
    dsimp only; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [show sz ≠ 0 by omega, ↓reduceIte]; omega
  refine wp_call_spec hAlloc ?_; dsimp only [vals]; rw [haSz]; dsimp only [Arg.val]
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

theorem arb_widen_ball_rad {v v' : ArbVal} {ve : Option Rat} {r0 δ : CReal}
    (hv : v.contains r0)
    (hadd : ∀ (b : RatBall) (e : Rat), v = .ball b → ve = some e →
      match v' with | .indet => True | .ball b' => b'.mid = b.mid ∧ b.rad + e ≤ b'.rad)
    (hnone : ve = none → v' = .indet)
    (hind : v = .indet → v' = .indet)
    (hδ : ∀ e : Rat, ve = some e → CReal.ofRat (-e) ≤ δ ∧ δ ≤ CReal.ofRat e) :
    v'.contains (r0 + δ) := by
  cases v with
  | indet => rw [hind rfl]; trivial
  | ball b =>
    cases ve with
    | none => rw [hnone rfl]; trivial
    | some e =>
      cases v' with
      | indet => trivial
      | ball b' =>
        obtain ⟨hmid, hrad⟩ := hadd b e rfl rfl
        obtain ⟨hlo, hhi⟩ := hv
        obtain ⟨hδlo, hδhi⟩ := hδ e rfl
        unfold ArbVal.contains CReal.inBall; dsimp only; rw [hmid]
        have h1 : CReal.ofRat (b.mid - b'.rad) ≤
            CReal.ofRat (b.mid - b.rad) + CReal.ofRat (-e) := by
          rw [← CReal.ofRat_add]; exact (CReal.ofRat_le_iff _ _).mpr (by grind)
        have h2 : CReal.ofRat (b.mid + b.rad) + CReal.ofRat e ≤
            CReal.ofRat (b.mid + b'.rad) := by
          rw [← CReal.ofRat_add]; exact (CReal.ofRat_le_iff _ _).mpr (by grind)
        exact ⟨by grind, by grind⟩

theorem wp_arb_widen_rad {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st : PoolState} {p errPtr : BitVec 64} {v : ArbVal} {ve : Option Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (herr : MagReads m errPtr ve)
    (hm : (ArbAt st p v ⋆ R) m)
    {k : Tup Val [] → Expr Val Cont rs}
    (hK : ∀ v' m',
      (∀ (b : RatBall) (e : Rat), v = .ball b → ve = some e →
        match v' with | .indet => True | .ball b' => b'.mid = b.mid ∧ b.rad + e ≤ b'.rad) →
      (ve = none → v' = .indet) → (v = .indet → v' = .indet) →
      (ArbAt st p v' ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
      (Arg.var (p + 24#64), Arg.var (p + 24#64), Arg.var errPtr, ()) k) m := by
  obtain ⟨mv, rv, hrel, hmu⟩ := arb_at_unpack hm
  obtain ⟨rm, re, hwfr, hvalr, hldr0, hldr1⟩ :=
    MagReads.load_pair (MagReads.of_magAt (by framecalc using hmu : (MagAt (p + 24#64) rv ⋆ _) m))
  obtain ⟨em, ee, hwfe, hvale, hlde0, hlde1⟩ := MagReads.load_pair herr
  refine wp_call_spec hMagAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨rm, re, em, ee, _, hldr0, hldr1, hlde0, hlde1, hwfr, hwfe,
    arbTrans_magAt_to_slot_sep (by framecalc using hmu : (MagAt (p + 24#64) rv ⋆ _) m),
    fun vz m' hle hm' => ?_⟩
  dsimp only; rw [hvalr, hvale] at hle
  obtain ⟨v', hrel', hm'p⟩ := arbAt_pack_auto (by framecalc using hm' :
    (ArfAt st p mv ⋆ MagAt (p + 24#64) vz ⋆ R) m')
  refine hK v' m' ?_ ?_ ?_ (by framecalc using hm'p)
  · intro b e hv he; subst hv; subst he; obtain ⟨rfl, rfl⟩ := hrel
    cases v' with
    | indet => trivial
    | ball b' =>
      obtain ⟨h1, h2⟩ := hrel'; injection h1 with hmid
      dsimp only; rw [h2] at hle; simp only [magAddOpt, magLe] at hle; exact ⟨hmid.symm, hle⟩
  · intro hnone; subst hnone
    have hvzN : vz = none := by cases rv <;> cases vz <;> simp [magAddOpt, magLe] at hle ⊢
    subst hvzN; cases v' with | indet => rfl | ball b' => cases hrel'.2
  · intro hind; subst hind
    rcases hrel with hnf | hrn
    · cases v' with | indet => rfl | ball b' => exact absurd hrel'.1 (hnf b'.mid)
    · subst hrn
      have hvzN : vz = none := by cases ve <;> cases vz <;> simp [magAddOpt, magLe] at hle ⊢
      subst hvzN; cases v' with | indet => rfl | ball b' => cases hrel'.2

theorem arb_bound_abs_of_ball {v : ArbVal} {q : Rat} {vm vb : Option Rat}
    (hv : v.contains (CReal.ofRat q))
    (hmag : ∀ b : RatBall, v = .ball b → magLe (some b.mid.abs) vm)
    (hadd : ∀ b : RatBall, v = .ball b → magLe (magAddOpt vm (some b.rad)) vb)
    (hind : v = .indet → vb = none) :
    magLe (some q.abs) vb := by
  cases v with
  | indet => rw [hind rfl]; trivial
  | ball b =>
    obtain ⟨hlo, hhi⟩ := CReal.inBall_ofRat.mp hv
    have hqLe : q.abs ≤ b.mid.abs + b.rad := by
      by_cases hq : 0 ≤ q <;> by_cases hm : 0 ≤ b.mid
      · rw [Rat.abs_of_nonneg hq, Rat.abs_of_nonneg hm]; grind
      · rw [Rat.abs_of_nonneg hq, Rat.abs_of_nonpos (by grind)]; grind
      · rw [Rat.abs_of_nonpos (by grind), Rat.abs_of_nonneg hm]; grind
      · rw [Rat.abs_of_nonpos (by grind), Rat.abs_of_nonpos (by grind)]; grind
    have h1 := hmag b rfl
    have h2 := hadd b rfl
    cases vb with
    | none => trivial
    | some qb =>
      cases vm with
      | none => simp [magAddOpt, magLe] at h2
      | some qm => simp only [magLe, magAddOpt] at h1 h2 ⊢; grind

theorem wp_arb_bound_abs {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st : PoolState} {poolPtr dst p : BitVec 64} {v : ArbVal} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hwf : st.Wf) (hv : v.contains (CReal.ofRat q))
    (hm : (BiPool.At poolPtr st ⋆ MagSlot dst ⋆ ArbAt st p v ⋆ R) m)
    {kMid k : Tup Val [] → Expr Val Cont rs}
    (hkMid : ∀ m1,
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
        (Arg.var dst, Arg.var dst, Arg.var (p + 24#64), ()) k) m1 →
      wp Γ Q X (kMid ()) m1)
    (hK : ∀ vb m', magLe (some q.abs) vb → (v = .indet → vb = none) →
      (BiPool.At poolPtr st ⋆ MagAt dst vb ⋆ ArbAt st p v ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "arf_get_mag"
      (Arg.var poolPtr, Arg.var dst, Arg.var p, ()) kMid) m := by
  obtain ⟨mv, rv, hrel, hmu⟩ := arb_at_unpack (by framecalc using hm : (ArbAt st p v ⋆ _) m)
  have hrf : ArfReads st m p mv := ArfReads.of_arfAt (by framecalc using hmu)
  refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st, mv, _, hwf, hrf, by framecalc using hmu, fun vm m1 hmag _ hm1 => ?_⟩
  dsimp only; refine hkMid m1 ?_
  obtain ⟨mm, me, hwfm, hvalm, hldm0, hldm1⟩ :=
    MagReads.load_pair (MagReads.of_magAt (by framecalc using hm1 : (MagAt dst vm ⋆ _) m1))
  obtain ⟨rm, re, hwfr, hvalr, hldr0, hldr1⟩ :=
    MagReads.load_pair (MagReads.of_magAt (by framecalc using hm1 : (MagAt (p + 24#64) rv ⋆ _) m1))
  refine wp_call_spec hMagAdd ?_; dsimp only [vals, Arg.val]
  refine ⟨mm, me, rm, re, _, hldm0, hldm1, hldr0, hldr1, hwfm, hwfr,
    arbTrans_magAt_to_slot_sep (by framecalc using hm1 : (MagAt dst vm ⋆ _) m1),
    fun vb m2 hadd hm2 => ?_⟩
  dsimp only; rw [hvalm, hvalr] at hadd
  have hind : v = .indet → vb = none := by
    intro hi; subst hi
    rcases hrel with hnf | hrn
    · have hvmN : vm = none := by
        cases mv with
        | finite q0 => exact absurd rfl (hnf q0)
        | posInf | negInf | nan => cases vm <;> simp [ArfVal.absMagOpt, magLe] at hmag ⊢
      subst hvmN; cases rv <;> cases vb <;> simp [magAddOpt, magLe] at hadd ⊢
    · subst hrn; cases vm <;> cases vb <;> simp [magAddOpt, magLe] at hadd ⊢
  have hm2p : (ArbAt st p v ⋆ (BiPool.At poolPtr st ⋆ MagAt dst vb ⋆ R)) m2 := by
    cases v with
    | indet => exact arb_at_pack hrel (by framecalc using hm2 :
        (ArfAt st p mv ⋆ MagAt (p + 24#64) rv ⋆ (BiPool.At poolPtr st ⋆ MagAt dst vb ⋆ R)) m2)
    | ball b => exact arb_at_pack hrel (by framecalc using hm2 :
        (ArfAt st p mv ⋆ MagAt (p + 24#64) rv ⋆ (BiPool.At poolPtr st ⋆ MagAt dst vb ⋆ R)) m2)
  refine hK vb m2 ?_ hind (by framecalc using hm2p)
  refine arb_bound_abs_of_ball (vm := vm) hv ?_ ?_ hind
  · intro b hb; subst hb; obtain ⟨rfl, rfl⟩ := hrel; exact hmag
  · intro b hb; subst hb; obtain ⟨rfl, rfl⟩ := hrel; exact hadd

theorem arb_ctx_restore_two {ctx pool scr : BitVec 64} {st : PoolState} {cap sz1 sz2 : Nat}
    (hcap : cap < 2 ^ 58) (hpos : 0 < scr.toNat) (hfit : scr.toNat + cap < 2 ^ 64)
    (hle : sz1 + sz2 ≤ cap) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbCtxPtrs ctx pool st (scr + BitVec.ofNat 64 (sz1 + sz2)) (cap - (sz1 + sz2)) ⋆
      region scr sz1 ⋆ region (scr + BitVec.ofNat 64 sz1) sz2 ⋆ R) m) :
    storeOk m i64 (ctx + 8#64) ∧
    storeOk (storeMem m i64 (ctx + 8#64) scr) i64 (ctx + 16#64) ∧
    (ArbCtxPtrs ctx pool st scr cap ⋆ R)
      (storeMem (storeMem m i64 (ctx + 8#64) scr) i64 (ctx + 16#64) (BitVec.ofNat 64 cap)) := by
  have hm12 := region_merge_step (a := sz1) (b := sz2) (by omega)
    (by framecalc using hm : (region scr sz1 ⋆ region (scr + BitVec.ofNat 64 sz1) sz2 ⋆ _) m)
  exact arbCtxPtrs_restore_after_sub (sz := sz1 + sz2) hcap hpos hfit hle (by framecalc using hm12)

private theorem arbSlot_ne_arbAt_t {st : PoolState} {p q : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbSlot p ⋆ ArbAt st q v ⋆ R) m) : p ≠ q := by
  intro heq; subst heq
  have hs := arb_slot_unpack (by framecalc using hm : (ArbSlot p ⋆ _) m)
  obtain ⟨_, _, _, ha⟩ := arb_at_unpack (by framecalc using hs : (ArbAt st p v ⋆ _) m)
  obtain ⟨_, _, _, hu⟩ := arfSlot_unpack (by framecalc using ha : (ArfSlot p ⋆ _) m)
  obtain ⟨_, _, _, _, hv⟩ := arfAt_unpack (by framecalc using hu : (ArfAt st p _ ⋆ _) m)
  exact arbTrans_sep_cell64_disjoint (by framecalc using hv : (cell64 p _ ⋆ cell64 p _ ⋆ _) m)

private theorem arbAt_ne_arbAt_t {st : PoolState} {p q : BitVec 64} {vp vq : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p vp ⋆ ArbAt st q vq ⋆ R) m) : p ≠ q :=
  arbSlot_ne_arbAt_t (by
    have hs := arbTrans_arbAt_to_slot_sep
      (by framecalc using hm : (ArbAt st p vp ⋆ (ArbAt st q vq ⋆ R)) m)
    exact (by framecalc using hs : (ArbSlot p ⋆ ArbAt st q vq ⋆ R) m))

private theorem arbUnaryPre_to_fresh_arf_mid {st : PoolState} {w res x : BitVec 64} {bx : RatBall}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot w ⋆ ArbUnaryPre st res x (.ball bx) ⋆ R) m) :
    ∃ Extra : Mem 64 → Prop,
      (ArfUnaryPre st w x (.finite bx.mid) ⋆ MagSlot (w + 24#64) ⋆ Extra ⋆ R) m ∧
      (∀ m' P, (ArfUnaryRest st w x (.finite bx.mid) ⋆ Extra ⋆ P) m' →
        (ArbSlot res ⋆ ArbUnaryRest st res x (.ball bx) ⋆ P) m') := by
  have hmws := arb_slot_unpack (by framecalc using hm : (ArbSlot w ⋆ _) m)
  have hNe : ∀ P, (ArfSlot w ⋆ ArfAt st x (.finite bx.mid) ⋆ P) m → w ≠ x := fun P h heq => by
    subst heq; obtain ⟨_, _, _, hu⟩ := arfSlot_unpack (by framecalc using h : (ArfSlot w ⋆ _) m)
    obtain ⟨_, _, _, _, hv⟩ := arfAt_unpack (by framecalc using hu : (ArfAt st w _ ⋆ _) m)
    exact arbTrans_sep_cell64_disjoint (by framecalc using hv : (cell64 w _ ⋆ cell64 w _ ⋆ _) m)
  unfold ArbUnaryPre at hmws; unfold ArfUnaryPre ArfUnaryRest ArbUnaryRest
  by_cases h1 : res = x
  · simp only [h1, ↓reduceIte] at hmws ⊢
    obtain ⟨_, _, ⟨rfl, rfl⟩, hmx⟩ :=
      arb_at_unpack (by framecalc using hmws : (ArbAt st x (.ball bx) ⋆ _) m)
    simp only [hNe _ (by framecalc using hmx), ↓reduceIte]
    refine ⟨MagAt (x + 24#64) (some bx.rad), by framecalc using hmx, fun m' P hm' => ?_⟩
    have h1' := arbTrans_arfAt_to_slot_sep (by framecalc using hm' : (ArfAt st x _ ⋆ _) m')
    have h2' := toMagSlot (by framecalc using h1' : (MagAt (x + 24#64) _ ⋆ _) m')
    have hpk := arb_slot_pack (by framecalc using h2' :
      (ArfSlot x ⋆ MagSlot (x + 24#64) ⋆ (emp ⋆ P)) m')
    framecalc using hpk
  · simp only [h1, ↓reduceIte] at hmws ⊢
    obtain ⟨_, _, ⟨rfl, rfl⟩, hmx⟩ :=
      arb_at_unpack (by framecalc using hmws : (ArbAt st x (.ball bx) ⋆ _) m)
    simp only [hNe _ (by framecalc using hmx), ↓reduceIte]
    refine ⟨ArbSlot res ⋆ MagAt (x + 24#64) (some bx.rad), by framecalc using hmx, fun m' P h => ?_⟩
    have hpx := arb_at_pack (v := .ball bx) ⟨rfl, rfl⟩ (by framecalc using h :
      (ArfAt st x (.finite bx.mid) ⋆ MagAt (x + 24#64) (some bx.rad) ⋆ (ArbSlot res ⋆ P)) m')
    framecalc using hpx

theorem wp_arb_copy_mid_to_fresh {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st : PoolState} {w res x : BitVec 64} {bx : RatBall} {R : Mem 64 → Prop} {m : Mem 64}
    (hArfSet : Γ.Has "arf_set" arfSetAliasSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec)
    (hwf : st.Wf) (hm : (ArbSlot w ⋆ ArbUnaryPre st res x (.ball bx) ⋆ R) m)
    {k : Tup Val [] → Expr Val Cont rs}
    (hK : ∀ m', (ArbAt st w (.ball (RatBall.point bx.mid)) ⋆
      ArbSlot res ⋆ ArbUnaryRest st res x (.ball bx) ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "arf_set" (Arg.var w, Arg.var x, ()) fun _ =>
      Expr.let_ (op2 (OpCode.add i64) (Arg.var w) (Arg.imm 24#64)) fun pr =>
      Expr.call (as := [i64]) (bs := []) "mag_zero" (Arg.var pr.1, ()) k) m := by
  obtain ⟨Ex, hm1, hback⟩ := arbUnaryPre_to_fresh_arf_mid hm
  refine wp_call_spec hArfSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, _, hwf, by framecalc using hm1, fun m1 hm1' => ?_⟩
  dsimp only; wp_unfold
  refine wp_call_spec hMagZero ?_; dsimp only [vals, Arg.val]
  refine ⟨_, by framecalc using hm1', fun m2 hm2 => ?_⟩; dsimp only
  have hm2a := arb_at_pack (v := .ball (RatBall.point bx.mid)) ⟨rfl, rfl⟩
    (by framecalc using hm2 : (ArfAt st w (.finite bx.mid) ⋆ MagAt (w + 24#64) (some 0) ⋆
      (ArfUnaryRest st w x (.finite bx.mid) ⋆ Ex ⋆ R)) m2)
  have hm2b := hback m2 (ArbAt st w (.ball (RatBall.point bx.mid)) ⋆ R) (by framecalc using hm2a)
  exact hK m2 (by framecalc using hm2b)

theorem magLe_div_ui_lower {a : Rat} {d : Nat} {vtb vden vrem : Option Rat}
    (ha : 0 ≤ a) (hd : 0 < d) (htb : magLe (some a) vtb) (hden : magLe vden (some (d : Rat)))
    (hdenNn : ∀ q, vden = some q → 0 ≤ q) (hrem : magLe (magDivOpt vtb vden) vrem) :
    magLe (some (a / (d : Rat))) vrem := by
  cases vrem with
  | none => trivial
  | some qr =>
    cases vtb with
    | none => simp [magDivOpt, magLe] at hrem
    | some qt =>
      cases vden with
      | none => simp [magLe] at hden
      | some qd =>
        by_cases hqd0 : qd = 0
        · simp [magDivOpt, hqd0, magLe] at hrem
        · simp only [magDivOpt, hqd0, ↓reduceIte, magLe] at hrem
          simp only [magLe] at htb hden
          have hqdPos : 0 < qd := Rat.lt_of_le_of_ne (hdenNn qd rfl) (Ne.symm hqd0)
          have hdPos : (0 : Rat) < (d : Rat) := by exact_mod_cast hd
          have hinv : ((d : Rat))⁻¹ ≤ qd⁻¹ := by
            have h1 := Rat.mul_le_mul_of_nonneg_left hden (Rat.le_of_lt (Rat.inv_pos.mpr hqdPos))
            rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt hqdPos)] at h1
            have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (Rat.inv_pos.mpr hdPos))
            rw [Rat.one_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hdPos),
              Rat.mul_one] at h2
            exact h2
          rw [Rat.div_def] at hrem ⊢
          exact Rat.le_trans (Rat.le_trans
            (Rat.mul_le_mul_of_nonneg_right htb (Rat.le_of_lt (Rat.inv_pos.mpr hdPos)))
            (Rat.mul_le_mul_of_nonneg_left hinv (Rat.le_trans ha htb))) hrem

theorem wp_arb_alloc_two_or_fail {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {ctx poolPtr scrPtr : BitVec 64} {st : PoolState} {scrCap sz1 sz2 : Nat}
    {a1 : Arg Val i64} {n2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (ha1 : a1.val = BitVec.ofNat 64 sz1) (hn2 : n2 * 40#64 = BitVec.ofNat 64 sz2)
    (hsz1Pos : 0 < sz1) (hsz1Mod : sz1 % 8 = 0) (hsz1Lt : sz1 < 2 ^ 57)
    (hsz2Pos : 0 < sz2) (hsz2Mod : sz2 % 8 = 0) (hsz2Lt : sz2 < 2 ^ 57)
    (hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ R) m)
    {kOk : Tup Val [i64] → Tup Val [i64] → Expr Val Cont rs}
    {kFail : Expr Val Cont rs}
    (hFail : ∀ m', (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ R) m' → wp Γ Q X kFail m')
    (hOk : ∀ m2, scrCap < 2 ^ 58 → 0 < scrPtr.toNat → scrPtr.toNat + scrCap < 2 ^ 64 →
      sz1 + sz2 ≤ scrCap → scrPtr ≠ 0#64 → (scrPtr + BitVec.ofNat 64 sz1) ≠ 0#64 →
      (ArbCtxPtrs ctx poolPtr st (scrPtr + BitVec.ofNat 64 (sz1 + sz2)) (scrCap - (sz1 + sz2)) ⋆
        region scrPtr sz1 ⋆ region (scrPtr + BitVec.ofNat 64 sz1) sz2 ⋆ R) m2 →
      wp Γ Q X (kOk (scrPtr, ()) (scrPtr + BitVec.ofNat 64 sz1, ())) m2) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc"
      (Arg.var ctx, a1, ()) fun p1 =>
        Expr.let_ (op2 (OpCode.mul i64) (Arg.imm n2) (Arg.imm 40#64)) fun s2 =>
        Expr.call (as := [i64, i64]) (bs := [i64]) "arb_ctx_alloc"
          (Arg.var ctx, Arg.var s2.1, ()) fun p2 =>
            .group (sig := [[]])
              (fun _ => .cons (fun _ =>
                Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 8#64)) fun a8 =>
                Expr.store (t := i64) (Arg.var scrPtr) (Arg.var a8.1)
                  (Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 16#64)) fun a16 =>
                  Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 scrCap)) (Arg.var a16.1) kFail))
                .nil)
              (fun Js =>
                Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                  (Arg.var p1.1) (Arg.imm 0#64)) fun c1 =>
                Expr.jnz (Arg.var c1.1) (.jump Js.1 ())
                  (Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                    (Arg.var p2.1) (Arg.imm 0#64)) fun c2 =>
                  Expr.jnz (Arg.var c2.1) (.jump Js.1 ()) (kOk p1 p2)))) m := by
  obtain ⟨hcap58, hscrPos, hscrFit, _⟩ := arbCtxPtrs_unpack hm
  have hFailJoin : ∀ p1 p2 m2 sCur cCur, (p1 = 0#64 ∨ p2 = 0#64) →
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) sCur ⋆ cell64 (ctx + 16#64) cCur ⋆
        BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆ R) m2 →
      wp Γ Q X (.group (sig := [[]])
        (fun _ => .cons (fun _ =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 8#64)) fun a8 =>
          Expr.store (t := i64) (Arg.var scrPtr) (Arg.var a8.1)
            (Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 16#64)) fun a16 =>
            Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 scrCap)) (Arg.var a16.1) kFail)) .nil)
        (fun Js =>
          Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
            (Arg.var p1) (Arg.imm 0#64)) fun c1 =>
          Expr.jnz (Arg.var c1.1) (.jump Js.1 ())
            (Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
              (Arg.var p2) (Arg.imm 0#64)) fun c2 =>
            Expr.jnz (Arg.var c2.1) (.jump Js.1 ()) (kOk (p1, ()) (p2, ()))))) m2 := by
    intro p1 p2 m2 sCur cCur hor hm2
    refine wp_join0_same (p1 = 0#64 ∨ p2 = 0#64) ?_ ?_
    · intro _ _; dsimp only [Blocks.get_here]
      obtain ⟨hok1, hok2, hctxF⟩ := arbCtxPtrs_restore_hdr hcap58 hscrPos hscrFit
        (by framecalc using hm2 : (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) sCur ⋆
          cell64 (ctx + 16#64) cCur ⋆ BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆ R) m2)
      wp_unfold; exact ⟨hok1, hok2, hFail _ hctxF⟩
    intro _ hJf
    fbranch h1 h1n; · wp_unfold; exact hJf (Or.inl h1)
    fbranch h2 h2n; · wp_unfold; exact hJf (Or.inr h2)
    change p1 ≠ 0#64 at h1n; change p2 ≠ 0#64 at h2n
    exact hor.elim (fun h => absurd h h1n) (fun h => absurd h h2n)
  have hMergeFail : ∀ sz m2, sz ≤ scrCap →
      (ArbCtxPtrs ctx poolPtr st (scrPtr + BitVec.ofNat 64 sz) (scrCap - sz) ⋆
        region scrPtr sz ⋆ R) m2 →
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + BitVec.ofNat 64 sz) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - sz)) ⋆
        BiPool.At poolPtr st ⋆ region scrPtr scrCap ⋆ R) m2 := fun sz m2 hle hm2 => by
    obtain ⟨_, _, _, hm2U⟩ := arbCtxPtrs_unpack (by framecalc using hm2 :
      (ArbCtxPtrs ctx poolPtr st (scrPtr + BitVec.ofNat 64 sz) (scrCap - sz) ⋆ _) m2)
    have hM := region_merge_eq (a := scrPtr) (n1 := sz) (n2 := scrCap - sz) (n := scrCap)
      (by omega) (by omega)
    have hmReg : ((region scrPtr sz ⋆ region (scrPtr + BitVec.ofNat 64 sz) (scrCap - sz)) ⋆
        (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + BitVec.ofNat 64 sz) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - sz)) ⋆
          BiPool.At poolPtr st ⋆ R)) m2 := by framecalc using hm2U
    rw [hM] at hmReg; framecalc using hmReg
  refine arbTrans_ctx_alloc_one_wp hAlloc ha1 hsz1Pos hsz1Mod (by omega) hm
    (fun m1 hm1 => by
      wp_unfold; refine arbTrans_ctx_alloc_one_wp hAlloc (aSz := Arg.var (n2 * 40#64)) hn2
        hsz2Pos hsz2Mod (by omega) hm1
        (fun m2 hm2 => by
          obtain ⟨_, _, _, hm2U⟩ := arbCtxPtrs_unpack hm2
          exact hFailJoin 0#64 0#64 m2 scrPtr (BitVec.ofNat 64 scrCap) (Or.inl rfl)
            (by framecalc using hm2U))
        (fun m2 _ _ _ h2Le _ hm2 => hFailJoin 0#64 scrPtr m2 (scrPtr + BitVec.ofNat 64 sz2)
          (BitVec.ofNat 64 (scrCap - sz2)) (Or.inl rfl) (hMergeFail sz2 m2 h2Le hm2)))
    (fun m1 _ _ _ h1Le hp1Nz hm1 => by
      wp_unfold
      have hm1R : (ArbCtxPtrs ctx poolPtr st (scrPtr + BitVec.ofNat 64 sz1) (scrCap - sz1) ⋆
          (region scrPtr sz1 ⋆ R)) m1 := by framecalc using hm1
      refine arbTrans_ctx_alloc_one_wp hAlloc (aSz := Arg.var (n2 * 40#64)) hn2
        hsz2Pos hsz2Mod (by omega) hm1R
        (fun m2 hm2 => hFailJoin scrPtr 0#64 m2 (scrPtr + BitVec.ofNat 64 sz1)
          (BitVec.ofNat 64 (scrCap - sz1)) (Or.inr rfl)
          (hMergeFail sz1 m2 h1Le (by framecalc using hm2)))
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
          refine wp_join0_same False (fun _ h => False.elim h) ?_
          intro _ _; fbranch h1 h1n; · exact absurd h1 hp1Nz
          fbranch h2 h2n; · exact absurd h2 hp2Nz
          exact hOk m2 hcap58 hscrPos hscrFit hsumLe hp1Nz hp2Nz (by framecalc using hm2)))

theorem wp_arb_widen_round_exit {Γ : Env} {Q : Post [i64]} {X : XPost}
    {ctx poolPtr scrPtr res x sumPtr xradPtr prec okB : BitVec 64}
    {st stB : PoolState} {scrCap sz1 sz2 : Nat} {bx : RatBall} {vsum : ArbVal}
    {f : CReal → CReal} {vr : Option Rat} {ExtraSlots R : Mem 64 → Prop} {mB : Mem 64}
    (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hSetRnd : Γ.Has "arb_set_round" arbSetRoundFullSpec)
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (hszLe : sz1 + sz2 ≤ scrCap)
    (hwfB : stB.Wf) (hExt0B : st.Extends stB) (hokB01 : okB = 0#64 ∨ okB = 1#64)
    (hCollapse : ∀ {P : Mem 64 → Prop} {m' : Mem 64},
      (ArbSlot sumPtr ⋆ MagSlot xradPtr ⋆ ExtraSlots ⋆ P) m' →
      (region scrPtr sz1 ⋆ region (scrPtr + BitVec.ofNat 64 sz1) sz2 ⋆ P) m')
    (hWiden : ∀ vsumW : ArbVal,
      (∀ (b : RatBall) (e : Rat), vsum = .ball b → vr = some e →
        match vsumW with | .indet => True | .ball b' => b'.mid = b.mid ∧ b.rad + e ≤ b'.rad) →
      (vr = none → vsumW = .indet) → (vsum = .indet → vsumW = .indet) →
      okB = 1#64 → ∀ r : CReal, CReal.inBall r bx → vsumW.contains (f r))
    (hmB : ((if okB = 1#64 then ArbAt stB sumPtr vsum ⋆ MagAt xradPtr vr ⋆ ExtraSlots
        else region scrPtr sz1 ⋆ region (scrPtr + BitVec.ofNat 64 sz1) sz2) ⋆
        ArbCtxPtrs ctx poolPtr stB (scrPtr + BitVec.ofNat 64 (sz1 + sz2)) (scrCap - (sz1 + sz2)) ⋆
        ArbSlot res ⋆ ArbUnaryRest stB res x (.ball bx) ⋆ R) mB)
    {eThen : Tup Cont [[i64]] → Expr Val Cont [i64]}
    (heThen : ∀ (Js : Tup Cont [[i64]]) mC,
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
        (Arg.var (sumPtr + 24#64), Arg.var (sumPtr + 24#64), Arg.var xradPtr, ()) fun _ =>
        Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "arb_set_round"
          (Arg.var ctx, Arg.var res, Arg.var sumPtr, Arg.var prec, ()) fun r =>
            .jump Js.1 (Arg.var r.1, ())) mC →
      wp Γ Q X (eThen Js) mC)
    (hQ : ∀ (rc : BitVec 64) (stF : PoolState) (vres : ArbVal) (mF : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → stF.Wf → st.Extends stF →
      (rc = 1#64 → (∀ r : CReal, CReal.inBall r bx → vres.contains (f r)) →
        (ArbCtxPtrs ctx poolPtr stF scrPtr scrCap ⋆ ArbAt stF res vres ⋆
          ArbUnaryRest stF res x (.ball bx) ⋆ R) mF → Q (1#64, ()) mF) ∧
      (rc = 0#64 →
        (ArbCtxPtrs ctx poolPtr stF scrPtr scrCap ⋆ ArbSlot res ⋆
          ArbUnaryRest stF res x (.ball bx) ⋆ R) mF → Q (0#64, ()) mF)) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun r =>
        Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 8#64)) fun a8 =>
        Expr.store (t := i64) (Arg.var scrPtr) (Arg.var a8.1)
          (Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 16#64)) fun a16 =>
          Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 scrCap)) (Arg.var a16.1)
            (.ret (Arg.var r.1, ())))) .nil)
      (fun Js =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
          (Arg.var okB) (Arg.imm 0#64)) fun c =>
        Expr.jnz (Arg.var c.1) (eThen Js) (.jump Js.1 (Arg.var okB, ())))) mB := by
  refine wp_join_vars1 (fun okF mF => ∃ (stF : PoolState) (vres : ArbVal),
      stF.Wf ∧ stB.Extends stF ∧ (okF = 0#64 ∨ okF = 1#64) ∧
      (okF = 1#64 → ∀ r, CReal.inBall r bx → vres.contains (f r)) ∧
      ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + BitVec.ofNat 64 (sz1 + sz2)) (scrCap - (sz1 + sz2)) ⋆
        region scrPtr sz1 ⋆ region (scrPtr + BitVec.ofNat 64 sz1) sz2 ⋆
        ArbUnaryRest stF res x (.ball bx) ⋆ R) mF)
    (fun _ okF mF ⟨stF, vres, hwfF, hExtF, hokF01, hinc, hmF⟩ => by
      dsimp only [Blocks.get_here]
      obtain ⟨hok1, hok2, hctxF⟩ :=
        arb_ctx_restore_two (sz1 := sz1) (sz2 := sz2) hcap58 hscrPos hscrFit hszLe
          (by framecalc using hmF :
            (ArbCtxPtrs ctx poolPtr stF (scrPtr + BitVec.ofNat 64 (sz1 + sz2))
                (scrCap - (sz1 + sz2)) ⋆
              region scrPtr sz1 ⋆ region (scrPtr + BitVec.ofNat 64 sz1) sz2 ⋆ _) mF)
      have hExtAll := PoolState.Extends.trans hExt0B hExtF
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      rcases hokF01 with rfl | rfl
      · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hctxF
        exact (hQ 0#64 stF .indet _ (Or.inl rfl) hwfF hExtAll).2 rfl (by framecalc using hctxF)
      · simp only [↓reduceIte] at hctxF
        exact (hQ 1#64 stF vres _ (Or.inr rfl) hwfF hExtAll).1 rfl (hinc rfl)
          (by framecalc using hctxF)) ?_
  intro Js hJf
  fbranch hokNz hok0; rotate_left
  · change okB = 0#64 at hok0; subst hok0
    simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmB
    wp_unfold; exact hJf 0#64 mB ⟨stB, .indet, hwfB, PoolState.Extends.refl stB, Or.inl rfl,
      fun h => absurd h (by decide),
      by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; framecalc using hmB⟩
  have hok1 : okB = 1#64 := hokB01.resolve_left hokNz
  subst hok1; simp only [↓reduceIte] at hmB
  refine heThen (Js, ()) mB ?_
  refine wp_arb_widen_rad hMagAdd (MagReads.of_magAt (by framecalc using hmB))
    (by framecalc using hmB) fun vsumW mC hadd hnone hind hmC => ?_
  have hresNeS : res ≠ sumPtr := arbSlot_ne_arbAt_t
    (by framecalc using hmC : (ArbSlot res ⋆ ArbAt stB sumPtr vsumW ⋆ _) mC)
  have hmU := arbUnaryPre_of_disj hresNeS
    (by framecalc using hmC : (ArbSlot res ⋆ ArbAt stB sumPtr vsumW ⋆ _) mC)
  refine wp_call_spec hSetRnd ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + BitVec.ofNat 64 (sz1 + sz2), stB, scrCap - (sz1 + sz2), vsumW, _,
    hwfB, by framecalc using hmU, fun okF stF vres mF _ hwfF hExtF => ?_⟩
  have hDone : ∀ (okV : BitVec 64) (v' : ArbVal) (mF : Mem 64),
      (okV = 0#64 ∨ okV = 1#64) →
      (okV = 1#64 → ∀ r, CReal.inBall r bx → v'.contains (f r)) →
      (ArbCtxPtrs ctx poolPtr stF (scrPtr + BitVec.ofNat 64 (sz1 + sz2)) (scrCap - (sz1 + sz2)) ⋆
        (if okV = 1#64 then ArbAt stF res v' else ArbSlot res) ⋆
        ArbUnaryRest stF res sumPtr vsumW ⋆ MagAt xradPtr vr ⋆ ExtraSlots ⋆
        ArbUnaryRest stB res x (.ball bx) ⋆ R) mF →
      wp Γ Q X (.jump (Js, ()).1 (Arg.var okV, ())) mF := fun okV v' mF h01 hinc hmF => by
    have h1 := arbTrans_arbUnaryRest_disj_sep hresNeS
      (by framecalc using hmF : (ArbUnaryRest stF res sumPtr vsumW ⋆ _) mF)
    have h1 := arbTrans_arbUnaryRest_mono_sep hExtF
      (by framecalc using h1 : (ArbUnaryRest stB res x (.ball bx) ⋆ _) mF)
    have h1 := arbTrans_magAt_to_slot_sep (by framecalc using h1 : (MagAt xradPtr _ ⋆ _) mF)
    have h1 := arbTrans_arbAt_to_slot_sep (by framecalc using h1 : (ArbAt stF sumPtr _ ⋆ _) mF)
    wp_unfold; exact hJf okV mF ⟨stF, v', hwfF, hExtF, h01, hinc, by
      have hc := hCollapse
        (by framecalc using h1 : (ArbSlot sumPtr ⋆ MagSlot xradPtr ⋆ ExtraSlots ⋆ _) mF)
      framecalc using hc⟩
  exact ⟨fun h1 hrnd _ hmF => by
      subst h1; dsimp only; exact hDone 1#64 vres mF (Or.inr rfl)
        (fun _ r hr => hrnd _ (hWiden vsumW hadd hnone hind rfl r hr))
        (by simp only [↓reduceIte]; framecalc using hmF),
    fun h0 hmF => by
      subst h0; dsimp only; exact hDone 0#64 .indet mF (Or.inl rfl)
        (fun h => absurd h (by decide))
        (by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; framecalc using hmF)⟩

private theorem atanPartialSum_one (m : Rat) : atanPartialSum m 1 = m := by
  simp [atanPartialSum, ratSum]; grind

private theorem atanPartialSum_succ (m : Rat) (k : Nat) :
    atanPartialSum m (k + 1) =
      if k % 2 = 1 then atanPartialSum m k - m ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat)
      else atanPartialSum m k + m ^ (2 * k + 1) / ((2 * k + 1 : Nat) : Rat) := by
  unfold atanPartialSum; simp only [ratSum]; split <;> grind

private theorem rat_pow_add_two (m : Rat) {k : Nat} (hk : 1 ≤ k) :
    m ^ (2 * k + 1) = m ^ (2 * k - 1 + 2) := by
  congr 1; omega

/-! ## 1. `arb_atan_small_wp` (`35`) -/

private abbrev AtanPost (Q : Post [i64]) (ctx poolPtr scrPtr res x : BitVec 64)
    (st : PoolState) (scrCap : Nat) (bx : RatBall) (R : Mem 64 → Prop) : Prop :=
  ∀ (rc : BitVec 64) (st' : PoolState) (vres : ArbVal) (m' : Mem 64),
    (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
    (rc = 1#64 → (∀ r : CReal, ArbVal.contains r (.ball bx) → (fun _ => True) r →
        vres.contains (cAtan r)) →
      (false = true → vres.isFinite = true → ∀ r : CReal, ArbVal.contains r (.ball bx) → True) →
      (ArbCtxPtrs ctx poolPtr st' scrPtr scrCap ⋆ ArbAt st' res vres ⋆
        ArbUnaryRest st' res x (.ball bx) ⋆ R) m' → Q (1#64, ()) m') ∧
    (rc = 0#64 → (ArbCtxPtrs ctx poolPtr st' scrPtr scrCap ⋆ ArbSlot res ⋆
        ArbUnaryRest st' res x (.ball bx) ⋆ R) m' → Q (0#64, ()) m')

private theorem atanSmallSlots_to_region (mw w : BitVec 64) {P : Mem 64 → Prop} (m' : Mem 64)
    (hm' : (MagSlot mw ⋆ MagSlot (mw + 16#64) ⋆ MagSlot (mw + 32#64) ⋆ MagSlot (mw + 48#64) ⋆
      ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆
      ArbSlot (w + 160#64) ⋆ P) m') :
    (region mw 64 ⋆ region w 200 ⋆ P) m' := by
  have h1 := arbTrans_magSlots_to_region_sep 4 (by decide)
    (by simp only [arbTrans_magSlots, BitVec.add_assoc]; framecalc using hm' :
      (arbTrans_magSlots mw 4 ⋆ _) m')
  have h2 := arbTrans_arbSlots_to_region_sep 5 (by decide)
    (by simp only [arbTrans_arbSlots, BitVec.add_assoc]; framecalc using h1 :
      (arbTrans_arbSlots w 5 ⋆ _) m')
  framecalc using h2

private abbrev AtanSmallBreak (ctx poolPtr scrPtr res x : BitVec 64) (st0 : PoolState)
    (scrCap : Nat) (bx : RatBall) (R : Mem 64 → Prop) (okB : BitVec 64) (mB : Mem 64) : Prop :=
  ∃ (stB : PoolState) (vsum' : ArbVal),
    stB.Wf ∧ st0.Extends stB ∧ (okB = 0#64 ∨ okB = 1#64) ∧
    (okB = 1#64 → vsum'.contains (cAtan (CReal.ofRat bx.mid))) ∧
    ((if okB = 1#64 then ArbAt stB (scrPtr + 64#64 + 160#64) vsum' ⋆
        MagAt (scrPtr + 16#64) (some bx.rad) ⋆
        (MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
          ArbSlot (scrPtr + 64#64) ⋆ ArbSlot (scrPtr + 64#64 + 40#64) ⋆
          ArbSlot (scrPtr + 64#64 + 80#64) ⋆ ArbSlot (scrPtr + 64#64 + 120#64))
      else region scrPtr 64 ⋆ region (scrPtr + 64#64) 200) ⋆
      ArbCtxPtrs ctx poolPtr stB (scrPtr + 264#64) (scrCap - 264) ⋆
      ArbSlot res ⋆ ArbUnaryRest stB res x (.ball bx) ⋆ R) mB

private abbrev AtanSmallLoop (ctx poolPtr scrPtr res x maxK : BitVec 64) (st0 : PoolState)
    (scrCap : Nat) (bx : RatBall) (vx2 : ArbVal) (R : Mem 64 → Prop)
    (meas : Nat) (vs : Tup Val [i64, i64]) (ml : Mem 64) : Prop :=
  ∃ (stL' : PoolState) (vpwr' vsum' : ArbVal),
    stL'.Wf ∧ st0.Extends stL' ∧ (vs.1 = 0#64 ∨ vs.1 = 1#64) ∧
    1 ≤ vs.2.1.toNat ∧ vs.2.1.toNat ≤ maxK.toNat + 1 ∧ meas = maxK.toNat + 1 - vs.2.1.toNat ∧
    (vs.1 = 1#64 → vx2.contains (CReal.ofRat (bx.mid * bx.mid)) ∧
      vpwr'.contains (CReal.ofRat (bx.mid ^ (2 * vs.2.1.toNat - 1))) ∧
      vsum'.contains (CReal.ofRat (atanPartialSum bx.mid vs.2.1.toNat))) ∧
    ((if vs.1 = 1#64 then
        ArbAt stL' (scrPtr + 64#64 + 40#64) vx2 ⋆ ArbAt stL' (scrPtr + 64#64 + 80#64) vpwr' ⋆
        ArbAt stL' (scrPtr + 64#64 + 160#64) vsum' ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆
        MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
        ArbSlot (scrPtr + 64#64) ⋆ ArbSlot (scrPtr + 64#64 + 120#64)
      else region scrPtr 64 ⋆ region (scrPtr + 64#64) 200) ⋆
      ArbCtxPtrs ctx poolPtr stL' (scrPtr + 264#64) (scrCap - 264) ⋆
      ArbSlot res ⋆ ArbUnaryRest stL' res x (.ball bx) ⋆ R) ml

private theorem atan_zero_mid_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st : PoolState} {ctx poolPtr scrPtr res x xradPtr : BitVec 64} {scrCap sz1 sz2 : Nat}
    {bx : RatBall} {Extra R : Mem 64 → Prop} {m4 : Mem 64}
    (hArfZero : Γ.Has "arf_zero" arfZeroSpec) (hMagSet : Γ.Has "mag_set" magSetSpec)
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (hszLe : sz1 + sz2 ≤ scrCap)
    (hwf : st.Wf) (hbm0 : bx.mid = 0)
    (hm4C : (ArbCtxPtrs ctx poolPtr st (scrPtr + BitVec.ofNat 64 (sz1 + sz2))
        (scrCap - (sz1 + sz2)) ⋆ ArbUnaryPre st res x (.ball bx) ⋆
      MagAt xradPtr (some bx.rad) ⋆ Extra ⋆ R) m4)
    (hCol : ∀ {P : Mem 64 → Prop} {m' : Mem 64},
      (MagSlot xradPtr ⋆ Extra ⋆ P) m' →
      (region scrPtr sz1 ⋆ region (scrPtr + BitVec.ofNat 64 sz1) sz2 ⋆ P) m')
    {k : Tup Val [] → Expr Val Cont [i64]}
    (hk : ∀ m5, wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "mag_set"
        (Arg.var (res + 24#64), Arg.var xradPtr, ()) fun _ =>
        Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 8#64)) fun a8 =>
        Expr.store (t := i64) (Arg.var scrPtr) (Arg.var a8.1)
          (Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 16#64)) fun a16 =>
          Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 scrCap)) (Arg.var a16.1)
            (.ret (Arg.imm 1#64, ())))) m5 → wp Γ Q X (k ()) m5)
    (hQ : AtanPost Q ctx poolPtr scrPtr res x st scrCap bx R) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := []) "arf_zero" (Arg.var res, ()) k) m4 := by
  have hm4S := (arbUnaryPre_extract (by framecalc using hm4C : (ArbUnaryPre st res x _ ⋆ _) m4)).2
  have hm4Sp := arb_slot_unpack (by framecalc using hm4S : (ArbSlot res ⋆ _) m4)
  refine wp_call_spec hArfZero ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, by framecalc using hm4Sp, fun m5 hm5 => ?_⟩; dsimp only; refine hk m5 ?_
  obtain ⟨rm5, re5, hwf5, hval5, hld50, hld51⟩ := MagReads.load_pair
    (MagReads.of_magAt (by framecalc using hm5 : (MagAt xradPtr (some bx.rad) ⋆ _) m5))
  refine wp_call_spec hMagSet ?_; dsimp only [vals, Arg.val]
  refine ⟨rm5, re5, _, hld50, hld51, hwf5, by framecalc using hm5, fun m6 hm6 => ?_⟩
  dsimp only; rw [hval5] at hm6
  have hm6a := arb_at_pack (v := .ball ⟨0, bx.rad, bx.rad_nonneg⟩) ⟨rfl, rfl⟩
    (by framecalc using hm6 : (ArfAt st res (.finite 0) ⋆ MagAt (res + 24#64) (some bx.rad) ⋆ _) m6)
  have hm6s := arbTrans_magAt_to_slot_sep (by framecalc using hm6a : (MagAt xradPtr _ ⋆ _) m6)
  have hm6R := hCol (by framecalc using hm6s : (MagSlot xradPtr ⋆ Extra ⋆ _) m6)
  obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := sz1) (sz2 := sz2)
    hcap58 hscrPos hscrFit hszLe (by framecalc using hm6R :
      (ArbCtxPtrs ctx poolPtr st (scrPtr + BitVec.ofNat 64 (sz1 + sz2)) (scrCap - (sz1 + sz2)) ⋆
        region scrPtr sz1 ⋆ region (scrPtr + BitVec.ofNat 64 sz1) sz2 ⋆ _) m6)
  wp_unfold; refine ⟨hok1, hok2, (hQ 1#64 st (.ball ⟨0, bx.rad, bx.rad_nonneg⟩) _
    (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl (fun r hr _ => ?_) (fun _ _ _ _ => trivial)
    (by framecalc using hctxF)⟩
  have hlip := cAtan_lipschitz_staged bx.rad_nonneg (x := r) (y := 0) (by
    rw [CReal.sub_zero]; obtain ⟨h1, h2⟩ := hr; rw [hbm0] at h1 h2; grind)
  rw [cAtan_zero, CReal.sub_zero] at hlip
  unfold ArbVal.contains CReal.inBall; simp only [Rat.zero_add]
  rw [show (0 : Rat) - bx.rad = -bx.rad by grind]; exact hlip

private theorem atan_small_cont_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st0 stL st1 : PoolState} {ctx poolPtr scrPtr w res x wp_ : BitVec 64}
    {scrCap prec_toNat : Nat} {bx : RatBall} {vx2 vpwr1 vsum : ArbVal} {vtb : Option Rat}
    {k maxK d : BitVec 64} {R : Mem 64 → Prop} {mL2 : Mem 64}
    (hDivSi : Γ.Has "arb_div_si" arbDivSiFullSpec) (hSub : Γ.Has "arb_sub" arbSubFullSpec)
    (hAdd : Γ.Has "arb_add" arbAddFullSpec) (hw : w = scrPtr + 64#64)
    (hk1 : 1 ≤ k.toNat) (hkLt : k.toNat < maxK.toNat)
    (hmaxKN : maxK.toNat = 2 * prec_toNat + 32) (hprecB : prec_toNat ≤ 2 ^ 28)
    (hdI : d.toInt = (2 * k.toNat + 1 : Int)) (hwf1 : st1.Wf) (hExtL : st0.Extends stL)
    (hExt1 : stL.Extends st1) (hx2In : vx2.contains (CReal.ofRat (bx.mid * bx.mid)))
    (hpwr1In : vpwr1.contains (CReal.ofRat (bx.mid ^ (2 * k.toNat + 1))))
    (hsumIn : vsum.contains (CReal.ofRat (atanPartialSum bx.mid k.toNat)))
    (hmL2C : (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 264#64) (scrCap - 264) ⋆
      ArbAt st1 (w + 40#64) vx2 ⋆ ArbAt st1 (w + 80#64) vpwr1 ⋆
      ArbAt st1 (w + 160#64) vsum ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆
      MagAt (scrPtr + 32#64) vtb ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 48#64) ⋆
      ArbSlot w ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot res ⋆
      ArbUnaryRest st1 res x (.ball bx) ⋆ R) mL2)
    {L : Cont [i64, i64]}
    (hBack : ∀ meas' vs ml, meas' < maxK.toNat + 1 - k.toNat →
      AtanSmallLoop ctx poolPtr scrPtr res x maxK st0 scrCap bx vx2 R meas' vs ml → L vs ml)
    {eCont : Expr Val Cont rs} {eSub eAdd : Tup Cont [[i64]] → Expr Val Cont rs}
    (heCont : ∀ m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_div_si"
        (Arg.var ctx, Arg.var (w + 120#64), Arg.var (w + 80#64),
          Arg.var d, Arg.var wp_, ()) fun r1 =>
        .group (sig := [[i64]]) (fun _ => .cons (fun r2 =>
          Expr.let_ (op2 (OpCode.add i64) (Arg.var k) (Arg.imm 1#64)) fun kn =>
          .jump L (Arg.var r2.1, Arg.var kn.1, ())) .nil)
          (fun Js => Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
            (Arg.var r1.1) (Arg.imm 0#64)) fun c1 =>
            Expr.jnz (Arg.var c1.1) (.group (sig := [[i64]])
              (fun _ => .cons (fun r => .jump Js.1 (Arg.var r.1, ())) .nil)
              (fun Js' => Expr.let_ (op2 (OpCode.and i64) (Arg.var k) (Arg.imm 1#64)) fun kb =>
                Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                  (Arg.var kb.1) (Arg.imm 0#64)) fun c2 =>
                Expr.jnz (Arg.var c2.1) (eSub Js') (eAdd Js')))
              (.jump Js.1 (Arg.var r1.1, ())))) m' → wp Γ Q X eCont m')
    (heSub : ∀ (Js : Tup Cont [[i64]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_sub"
        (Arg.var ctx, Arg.var (w + 160#64), Arg.var (w + 160#64),
          Arg.var (w + 120#64), Arg.var wp_, ()) fun r =>
        .jump Js.1 (Arg.var r.1, ())) m' → wp Γ Q X (eSub Js) m')
    (heAdd : ∀ (Js : Tup Cont [[i64]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_add"
        (Arg.var ctx, Arg.var (w + 160#64), Arg.var (w + 160#64),
          Arg.var (w + 120#64), Arg.var wp_, ()) fun r =>
        .jump Js.1 (Arg.var r.1, ())) m' → wp Γ Q X (eAdd Js) m') :
    wp Γ Q X eCont mL2 := by
  refine heCont mL2 ?_
  have hw32 : w + 120#64 ≠ w + 80#64 := arbSlot_ne_arbAt_t
    (by framecalc using hmL2C : (ArbSlot (w + 120#64) ⋆ ArbAt st1 (w + 80#64) vpwr1 ⋆ _) mL2)
  have hmDivU := arbUnaryPre_of_disj hw32
    (by framecalc using hmL2C : (ArbSlot (w + 120#64) ⋆ ArbAt st1 (w + 80#64) vpwr1 ⋆ _) mL2)
  refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 264#64, st1, scrCap - 264, vpwr1, _, hwf1,
    by framecalc using hmDivU, fun ok2 st2 vterm mL3 _ hwf2 hExt2 => ?_⟩
  have hExtL2 := PoolState.Extends.trans hExtL (PoolState.Extends.trans hExt1 hExt2)
  have hk1Lt : (k + 1#64).toNat = k.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro h1 hdiv hmL3; subst h1; dsimp only
    have h := restDisj hw32
      (by framecalc using hmL3 : (ArbUnaryRest st2 (w + 120#64) (w + 80#64) vpwr1 ⋆ _) mL3)
    have h := monoArb hExt2 (by framecalc using h : (ArbAt st1 (w + 40#64) _ ⋆ _) mL3)
    have h := monoArb hExt2 (by framecalc using h : (ArbAt st1 (w + 160#64) _ ⋆ _) mL3)
    have hmL3r := monoRest hExt2 (by framecalc using h : (ArbUnaryRest st1 res x _ ⋆ _) mL3)
    have htermIn : vterm.contains (CReal.ofRat (bx.mid ^ (2 * k.toNat + 1) /
        ((2 * k.toNat + 1 : Nat) : Rat))) := by
      have h := hdiv _ hpwr1In (by omega)
      have hdN' : d.toInt = ((2 * k.toNat + 1 : Nat) : Int) := by omega
      rw [hdN', Rat.intCast_natCast, ← CReal.ofRat_div] at h; exact h
    refine wp_join_vars1 (fun ok3 mL4 => ∃ (st3 : PoolState) (vsum' : ArbVal),
        st3.Wf ∧ st2.Extends st3 ∧ (ok3 = 0#64 ∨ ok3 = 1#64) ∧
        (ok3 = 1#64 → vsum'.contains (CReal.ofRat (atanPartialSum bx.mid (k.toNat + 1)))) ∧
        ((if ok3 = 1#64 then
            ArbAt st3 (w + 40#64) vx2 ⋆ ArbAt st3 (w + 80#64) vpwr1 ⋆
            ArbAt st3 (w + 160#64) vsum' ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆
            MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
            ArbSlot w ⋆ ArbSlot (w + 120#64)
          else region scrPtr 64 ⋆ region w 200) ⋆
          ArbCtxPtrs ctx poolPtr st3 (scrPtr + 264#64) (scrCap - 264) ⋆
          ArbSlot res ⋆ ArbUnaryRest st3 res x (.ball bx) ⋆ R) mL4)
      (fun _ ok3 mL4 ⟨st3, vsum', hwf3, hExt3, hok301, hsum'In, hmL4⟩ => by
        dsimp only [Blocks.get_here]; wp_unfold
        refine hBack (maxK.toNat + 1 - (k + 1#64).toNat) (ok3, k + 1#64, ()) mL4
          (by rw [hk1Lt]; omega) ⟨st3, vpwr1, vsum', hwf3,
            PoolState.Extends.trans hExtL2 hExt3, hok301,
            by dsimp only; rw [hk1Lt]; omega, by dsimp only; rw [hk1Lt]; omega, rfl,
            fun h1 => ⟨hx2In,
              by dsimp only; rw [hk1Lt, show 2 * (k.toNat + 1) - 1 = 2 * k.toNat + 1 by omega]
                 exact hpwr1In,
              by dsimp only; rw [hk1Lt]; exact hsum'In h1⟩,
            by rw [← hw]; exact hmL4⟩) ?_
    intro Js hJs
    fbranch hdivNz hne; rotate_left; · exact absurd hne (by decide)
    refine wp_join_group (fun xs ml => Js xs ml)
      (fun _ _ _ h => by dsimp only [Blocks.get_here]; wp_unfold; exact h) fun Js' hJs' => ?_
    have hw43 : w + 160#64 ≠ w + 120#64 := arbAt_ne_arbAt_t (by framecalc using hmL3r :
      (ArbAt st2 (w + 160#64) vsum ⋆ ArbAt st2 (w + 120#64) vterm ⋆ _) mL3)
    have hmBinS : (ArbBinPre st2 (w + 160#64) (w + 160#64) (w + 120#64) vsum vterm ⋆
        ArbCtxPtrs ctx poolPtr st2 (scrPtr + 264#64) (scrCap - 264) ⋆
        ArbAt st2 (w + 40#64) vx2 ⋆ ArbAt st2 (w + 80#64) vpwr1 ⋆
        MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagAt (scrPtr + 32#64) vtb ⋆ MagSlot scrPtr ⋆
        MagSlot (scrPtr + 48#64) ⋆ ArbSlot w ⋆ ArbSlot res ⋆
        ArbUnaryRest st2 res x (.ball bx) ⋆ R) mL3 := by
      unfold ArbBinPre; simp only [↓reduceIte, hw43]; framecalc using hmL3r
    have hfailStep : ∀ (st3 : PoolState) (mL4 : Mem 64), st3.Wf → st2.Extends st3 →
        (ArbCtxPtrs ctx poolPtr st3 (scrPtr + 264#64) (scrCap - 264) ⋆
          ArbSlot (w + 160#64) ⋆ ArbAt st3 (w + 120#64) vterm ⋆
          ArbAt st2 (w + 40#64) vx2 ⋆ ArbAt st2 (w + 80#64) vpwr1 ⋆
          MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagAt (scrPtr + 32#64) vtb ⋆
          MagSlot scrPtr ⋆ MagSlot (scrPtr + 48#64) ⋆ ArbSlot w ⋆
          ArbSlot res ⋆ ArbUnaryRest st2 res x (.ball bx) ⋆ R) mL4 →
        wp Γ Q X (Expr.jump Js' (Arg.var 0#64, ())) mL4 := fun st3 mL4 hwf3 hExt3 hmL4 => by
      have h := monoRest hExt3 (by framecalc using hmL4 : (ArbUnaryRest st2 res x _ ⋆ _) mL4)
      have h := toMagSlot (by framecalc using h : (MagAt (scrPtr + 16#64) _ ⋆ _) mL4)
      have h := toMagSlot (by framecalc using h : (MagAt (scrPtr + 32#64) _ ⋆ _) mL4)
      have h := toArbSlot (by framecalc using h : (ArbAt st2 (w + 40#64) _ ⋆ _) mL4)
      have h := toArbSlot (by framecalc using h : (ArbAt st2 (w + 80#64) _ ⋆ _) mL4)
      have h := toArbSlot (by framecalc using h : (ArbAt st3 (w + 120#64) _ ⋆ _) mL4)
      wp_unfold; exact hJs' (0#64, ()) mL4 (hJs 0#64 mL4 ⟨st3, .indet, hwf3, hExt3, Or.inl rfl,
        fun h => absurd h (by decide),
        by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
           have hc := atanSmallSlots_to_region scrPtr w mL4 (by framecalc using h)
           framecalc using hc⟩)
    have hokStep : ∀ (st3 : PoolState) (vsum' : ArbVal) (mL4 : Mem 64), st3.Wf → st2.Extends st3 →
        vsum'.contains (CReal.ofRat (atanPartialSum bx.mid (k.toNat + 1))) →
        (ArbCtxPtrs ctx poolPtr st3 (scrPtr + 264#64) (scrCap - 264) ⋆
          ArbAt st3 (w + 160#64) vsum' ⋆ ArbAt st3 (w + 120#64) vterm ⋆
          ArbAt st2 (w + 40#64) vx2 ⋆ ArbAt st2 (w + 80#64) vpwr1 ⋆
          MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagAt (scrPtr + 32#64) vtb ⋆
          MagSlot scrPtr ⋆ MagSlot (scrPtr + 48#64) ⋆ ArbSlot w ⋆
          ArbSlot res ⋆ ArbUnaryRest st2 res x (.ball bx) ⋆ R) mL4 →
        wp Γ Q X (Expr.jump Js' (Arg.var 1#64, ())) mL4 :=
      fun st3 vsum' mL4 hwf3 hExt3 hsum' hmL4 => by
        have h := monoArb hExt3 (by framecalc using hmL4 : (ArbAt st2 (w + 40#64) _ ⋆ _) mL4)
        have h := monoArb hExt3 (by framecalc using h : (ArbAt st2 (w + 80#64) _ ⋆ _) mL4)
        have h := monoRest hExt3 (by framecalc using h : (ArbUnaryRest st2 res x _ ⋆ _) mL4)
        have h := toMagSlot (by framecalc using h : (MagAt (scrPtr + 32#64) _ ⋆ _) mL4)
        have h := toArbSlot (by framecalc using h : (ArbAt st3 (w + 120#64) _ ⋆ _) mL4)
        wp_unfold; exact hJs' (1#64, ()) mL4 (hJs 1#64 mL4 ⟨st3, vsum', hwf3, hExt3, Or.inr rfl,
          fun _ => hsum', by simp only [↓reduceIte]; framecalc using h⟩)
    fbranch hodd heven
    · have hmod1 : k.toNat % 2 = 1 := by
        have : (k &&& 1#64).toNat ≠ 0 := fun h0 => hodd (BitVec.eq_of_toNat_eq h0)
        rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.and_one_is_mod] at this; omega
      refine heSub (Js', ()) mL3 ?_; refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 264#64, st2, scrCap - 264, vsum, vterm, _, hwf2,
        by framecalc using hmBinS, fun ok3 st3 vsum' mL4 _ hwf3 hExt3 => ⟨fun h1 hsub _ hmL4 => by
          subst h1; dsimp only
          have hmL4u := binLeft hw43 (by framecalc using hmL4 :
            (ArbBinRest st3 (w + 160#64) (w + 160#64) (w + 120#64) vsum vterm ⋆ _) mL4)
          refine hokStep st3 vsum' mL4 hwf3 hExt3 ?_ (by framecalc using hmL4u)
          rw [atanPartialSum_succ]; simp only [hmod1, ↓reduceIte, CReal.ofRat_sub]
          exact hsub _ _ hsumIn htermIn trivial,
        fun h0 hmL4 => by
          subst h0; dsimp only
          have hmL4u := binLeft hw43 (by framecalc using hmL4 :
            (ArbBinRest st3 (w + 160#64) (w + 160#64) (w + 120#64) vsum vterm ⋆ _) mL4)
          exact hfailStep st3 mL4 hwf3 hExt3 (by framecalc using hmL4u)⟩⟩
    · have hmod0 : k.toNat % 2 = 0 := by
        have := congrArg BitVec.toNat heven
        rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
          show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod] at this; exact this
      refine heAdd (Js', ()) mL3 ?_; refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 264#64, st2, scrCap - 264, vsum, vterm, _, hwf2,
        by framecalc using hmBinS, fun ok3 st3 vsum' mL4 _ hwf3 hExt3 => ⟨fun h1 hadd _ hmL4 => by
          subst h1; dsimp only
          have hmL4u := binLeft hw43 (by framecalc using hmL4 :
            (ArbBinRest st3 (w + 160#64) (w + 160#64) (w + 120#64) vsum vterm ⋆ _) mL4)
          refine hokStep st3 vsum' mL4 hwf3 hExt3 ?_ (by framecalc using hmL4u)
          rw [atanPartialSum_succ, ite_eq_right (by omega), CReal.ofRat_add]
          exact hadd _ _ hsumIn htermIn trivial,
        fun h0 hmL4 => by
          subst h0; dsimp only
          have hmL4u := binLeft hw43 (by framecalc using hmL4 :
            (ArbBinRest st3 (w + 160#64) (w + 160#64) (w + 120#64) vsum vterm ⋆ _) mL4)
          exact hfailStep st3 mL4 hwf3 hExt3 (by framecalc using hmL4u)⟩⟩
  · intro h0 hmL3; subst h0; dsimp only
    have hmL3u := restDisj hw32
      (by framecalc using hmL3 : (ArbUnaryRest st2 (w + 120#64) (w + 80#64) vpwr1 ⋆ _) mL3)
    refine wp_join_vars1 (fun ok3 mL4 => ok3 = 0#64 ∧
        (region scrPtr 64 ⋆ region w 200 ⋆
          ArbCtxPtrs ctx poolPtr st2 (scrPtr + 264#64) (scrCap - 264) ⋆
          ArbSlot res ⋆ ArbUnaryRest st2 res x (.ball bx) ⋆ R) mL4)
      (fun _ ok3 mL4 ⟨hok30, hmL4⟩ => by
        subst hok30; dsimp only [Blocks.get_here]; wp_unfold
        exact hBack (maxK.toNat + 1 - (k + 1#64).toNat) (0#64, k + 1#64, ()) mL4
          (by rw [hk1Lt]; omega) ⟨st2, .indet, .indet, hwf2, hExtL2, Or.inl rfl,
            by dsimp only; rw [hk1Lt]; omega, by dsimp only; rw [hk1Lt]; omega, rfl,
            fun h => by dsimp only at h; exact absurd h (by decide),
            by dsimp only; simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
               rw [← hw]; exact hmL4⟩) ?_
    intro _ hJs; fbranch h0' hne'; · exact absurd rfl h0'
    have h := monoRest hExt2 (by framecalc using hmL3u : (ArbUnaryRest st1 res x _ ⋆ _) mL3)
    have h := toMagSlot (by framecalc using h : (MagAt (scrPtr + 16#64) _ ⋆ _) mL3)
    have h := toMagSlot (by framecalc using h : (MagAt (scrPtr + 32#64) _ ⋆ _) mL3)
    have h := toArbSlot (by framecalc using h : (ArbAt st1 (w + 40#64) _ ⋆ _) mL3)
    have h := toArbSlot (by framecalc using h : (ArbAt st2 (w + 80#64) _ ⋆ _) mL3)
    have h := toArbSlot (by framecalc using h : (ArbAt st1 (w + 160#64) _ ⋆ _) mL3)
    wp_unfold; exact hJs 0#64 mL3 ⟨rfl, by
      have hc := atanSmallSlots_to_region scrPtr w mL3 (by framecalc using h)
      framecalc using hc⟩

private theorem atan_small_mul_fail_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st st0 : PoolState} {ctx poolPtr scrPtr res x : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {vam : Option Rat} {R : Mem 64 → Prop} {m6 : Mem 64}
    (hSet : Γ.Has "arb_set" arbSetFullSpec)
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (h264Le : 64 + 200 ≤ scrCap)
    (hwf0 : st0.Wf) (hExt0 : st.Extends st0)
    (hm6r : (ArbCtxPtrs ctx poolPtr st0 (scrPtr + 264#64) (scrCap - 264) ⋆
      ArbSlot (scrPtr + 64#64 + 40#64) ⋆ ArbAt st0 (scrPtr + 64#64) (.ball (RatBall.point bx.mid)) ⋆
      MagAt scrPtr vam ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆ MagSlot (scrPtr + 32#64) ⋆
      MagSlot (scrPtr + 48#64) ⋆ ArbSlot (scrPtr + 64#64 + 80#64) ⋆
      ArbSlot (scrPtr + 64#64 + 120#64) ⋆ ArbSlot (scrPtr + 64#64 + 160#64) ⋆
      ArbSlot res ⋆ ArbUnaryRest st0 res x (.ball bx) ⋆ R) m6)
    {eLoop : Tup Cont [[i64, i64]] → Tup Cont [[i64, i64]] →
      Tup Val [i64, i64] → Expr Val Cont [i64]}
    {eExit : Tup Cont [[i64]] → Tup Val [i64, i64] → Expr Val Cont [i64]}
    {kAfter : Tup Val [] → Expr Val Cont [i64]}
    (hkAfter : ∀ m8,
      wp Γ Q X (.group (sig := [[i64, i64]])
        (fun _ => .cons (fun r => .group (sig := [[i64]])
          (fun _ => .cons (fun rF =>
            Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 8#64)) fun a8 =>
            Expr.store (t := i64) (Arg.var scrPtr) (Arg.var a8.1)
              (Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 16#64)) fun a16 =>
              Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 scrCap)) (Arg.var a16.1)
                (.ret (Arg.var rF.1, ())))) .nil)
          (fun Js =>
            Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
              (Arg.var r.1) (Arg.imm 0#64)) fun c =>
            Expr.jnz (Arg.var c.1) (eExit Js r) (.jump Js.1 (Arg.var r.1, ())))) .nil)
        (fun Jb => .group (sig := [[i64, i64]])
          (fun L => .cons (fun vs =>
            Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
              (Arg.var vs.1) (Arg.imm 0#64)) fun c =>
            Expr.jnz (Arg.var c.1) (eLoop Jb L vs)
              (.jump Jb.1 (Arg.var vs.1, Arg.var vs.2.1, ()))) .nil)
          (fun L => .jump L.1 (Arg.var 0#64, Arg.imm 1#64, ())))) m8 →
      wp Γ Q X (kAfter ()) m8)
    (hQ : AtanPost Q ctx poolPtr scrPtr res x st scrCap bx R) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "arb_set"
      (Arg.var (scrPtr + 64#64 + 160#64), Arg.var (scrPtr + 64#64), ()) fun _ =>
      Expr.call (as := [i64, i64]) (bs := []) "arb_set"
        (Arg.var (scrPtr + 64#64 + 80#64), Arg.var (scrPtr + 64#64), ()) kAfter) m6 := by
  let w := scrPtr + 64#64
  have hw40 : w + 160#64 ≠ w :=
    arbSlot_ne_arbAt_t (by framecalc using hm6r : (ArbSlot (w + 160#64) ⋆ ArbAt st0 w _ ⋆ _) m6)
  have hm6S4 := arbUnaryPre_of_disj hw40
    (by framecalc using hm6r : (ArbSlot (w + 160#64) ⋆ ArbAt st0 w _ ⋆ _) m6)
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st0, .ball (RatBall.point bx.mid), _, hwf0, by framecalc using hm6S4, fun m7 hm7 => ?_⟩
  dsimp only
  have hm7u := restDisj hw40 (by framecalc using hm7 : (ArbUnaryRest st0 (w + 160#64) w _ ⋆ _) m7)
  have hw20 : w + 80#64 ≠ w :=
    arbSlot_ne_arbAt_t (by framecalc using hm7u : (ArbSlot (w + 80#64) ⋆ ArbAt st0 w _ ⋆ _) m7)
  have hm7S2 := arbUnaryPre_of_disj hw20
    (by framecalc using hm7u : (ArbSlot (w + 80#64) ⋆ ArbAt st0 w _ ⋆ _) m7)
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st0, .ball (RatBall.point bx.mid), _, hwf0, by framecalc using hm7S2, fun m8 hm8 => ?_⟩
  dsimp only; refine hkAfter m8 ?_
  have h := restDisj hw20 (by framecalc using hm8 : (ArbUnaryRest st0 (w + 80#64) w _ ⋆ _) m8)
  have h := toMagSlot (by framecalc using h : (MagAt scrPtr _ ⋆ _) m8)
  have h := toMagSlot (by framecalc using h : (MagAt (scrPtr + 16#64) _ ⋆ _) m8)
  have h := toArbSlot (by framecalc using h : (ArbAt st0 w _ ⋆ _) m8)
  have h := toArbSlot (by framecalc using h : (ArbAt st0 (w + 80#64) _ ⋆ _) m8)
  have h := toArbSlot (by framecalc using h : (ArbAt st0 (w + 160#64) _ ⋆ _) m8)
  have hm8R := atanSmallSlots_to_region scrPtr w m8 (by framecalc using h)
  refine wp_join_vars2 (fun okB _ mB => okB = 0#64 ∧
      (ArbCtxPtrs ctx poolPtr st0 (scrPtr + 264#64) (scrCap - 264) ⋆
        region scrPtr 64 ⋆ region w 200 ⋆ ArbSlot res ⋆ ArbUnaryRest st0 res x (.ball bx) ⋆ R) mB)
    ?_ ?_; rotate_left
  · intro Jbrk hJbrk
    refine wp_loop_group (fun _ vs ml => vs.1 = 0#64 ∧
        (ArbCtxPtrs ctx poolPtr st0 (scrPtr + 264#64) (scrCap - 264) ⋆
          region scrPtr 64 ⋆ region w 200 ⋆ ArbSlot res ⋆
          ArbUnaryRest st0 res x (.ball bx) ⋆ R) ml) ?_ ?_
    · rintro _ _ ⟨ok, k, ⟨⟩⟩ ml _ ⟨hok0, hml⟩; subst hok0; dsimp only [Blocks.get_here]
      fbranch h0' hne; · exact absurd rfl h0'
      wp_unfold; exact hJbrk 0#64 k ml ⟨rfl, hml⟩
    · intro _ hL; wp_unfold; exact hL 0 (0#64, 1#64, ()) m8 ⟨rfl, by framecalc using hm8R⟩
  intro _ okB _ mB ⟨hokB0, hmB⟩; subst hokB0; dsimp only [Blocks.get_here]
  refine wp_join_vars1 (fun okF mF => okF = 0#64 ∧
      (ArbCtxPtrs ctx poolPtr st0 (scrPtr + 264#64) (scrCap - 264) ⋆
        region scrPtr 64 ⋆ region w 200 ⋆ ArbSlot res ⋆ ArbUnaryRest st0 res x (.ball bx) ⋆ R) mF)
    (fun _ okF mF ⟨hokF0, hmF⟩ => by
      subst hokF0; dsimp only [Blocks.get_here]
      obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := 64) (sz2 := 200)
        hcap58 hscrPos hscrFit h264Le (by framecalc using hmF :
          (ArbCtxPtrs ctx poolPtr st0 (scrPtr + 264#64) (scrCap - 264) ⋆
            region scrPtr 64 ⋆ region (scrPtr + 64#64) 200 ⋆ _) mF)
      wp_unfold; exact ⟨hok1, hok2, (hQ 0#64 st0 .indet _ (Or.inl rfl) hwf0 hExt0).2
        rfl (by framecalc using hctxF)⟩) ?_
  intro _ hJf; fbranch h0' hne; · exact absurd rfl h0'
  wp_unfold; exact hJf 0#64 mB ⟨rfl, hmB⟩

private theorem atan_small_loop_iter {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st0 stL : PoolState} {ctx poolPtr scrPtr res x prec wp_ k maxK : BitVec 64}
    {scrCap : Nat} {bx : RatBall} {vx2 vpwr vsum : ArbVal} {R : Mem 64 → Prop} {ml : Mem 64}
    (hMul : Γ.Has "arb_mul" arbMulFullSpec) (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec) (hMagUiLo : Γ.Has "mag_set_ui_lower" magSetUiLowerSpec)
    (hMagDiv : Γ.Has "mag_div" magDivSpec)
    (hmidHalf : bx.mid.abs ≤ 1 / 2) (hprec : prec.toNat ≤ 2 ^ 28)
    (hcap2 : scrCap - 264 < 2 ^ 58) (hpos2 : 0 < (scrPtr + 264#64).toNat)
    (hfit2 : (scrPtr + 264#64).toNat + (scrCap - 264) < 2 ^ 64)
    (hmaxKN : maxK.toNat = 2 * prec.toNat + 32)
    (hwfL : stL.Wf) (hExtL : st0.Extends stL) (hk1 : 1 ≤ k.toNat) (hkLe : k.toNat ≤ maxK.toNat + 1)
    (hx2In : vx2.contains (CReal.ofRat (bx.mid * bx.mid)))
    (hpwrIn : vpwr.contains (CReal.ofRat (bx.mid ^ (2 * k.toNat - 1))))
    (hsumIn : vsum.contains (CReal.ofRat (atanPartialSum bx.mid k.toNat)))
    (hml : (ArbAt stL (scrPtr + 64#64 + 40#64) vx2 ⋆ ArbAt stL (scrPtr + 64#64 + 80#64) vpwr ⋆
      ArbAt stL (scrPtr + 64#64 + 160#64) vsum ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆
      MagSlot scrPtr ⋆ MagSlot (scrPtr + 32#64) ⋆ MagSlot (scrPtr + 48#64) ⋆
      ArbSlot (scrPtr + 64#64) ⋆ ArbSlot (scrPtr + 64#64 + 120#64) ⋆
      ArbCtxPtrs ctx poolPtr stL (scrPtr + 264#64) (scrCap - 264) ⋆
      ArbSlot res ⋆ ArbUnaryRest stL res x (.ball bx) ⋆ R) ml)
    {Jbrk : Cont [i64, i64]}
    (hJbrk : ∀ okB kB mB, AtanSmallBreak ctx poolPtr scrPtr res x st0 scrCap bx R okB mB →
      Jbrk (okB, kB, ()) mB)
    {eIter eStop eCont : Expr Val Cont [i64]}
    {eAfterMul : Tup Val [i64] → Expr Val Cont [i64]}
    {kAfterLoad : BitVec 64 → Expr Val Cont [i64]}
    {kMid kAfterMag kS1 kS2 : Tup Val [] → Expr Val Cont [i64]}
    {eCheck : Tup Cont [[]] → Expr Val Cont [i64]}
    {stopExp : BitVec 64}
    (heIter : ∀ m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_mul"
        (Arg.var ctx, Arg.var (scrPtr + 64#64 + 80#64), Arg.var (scrPtr + 64#64 + 80#64),
          Arg.var (scrPtr + 64#64 + 40#64), Arg.var wp_, ()) fun r =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
          (Arg.var r.1) (Arg.imm 0#64)) fun c =>
        Expr.jnz (Arg.var c.1) (.jump Jbrk (Arg.var r.1, Arg.var k, ())) (eAfterMul r)) m' →
      wp Γ Q X eIter m')
    (heAfterMul : ∀ m',
      wp Γ Q X (Expr.load i64 (Arg.var ctx) kAfterLoad) m' → wp Γ Q X (eAfterMul (1#64, ())) m')
    (hkAfterLoad : ∀ ld m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "arf_get_mag"
        (Arg.var ld, Arg.var (scrPtr + 32#64), Arg.var (scrPtr + 64#64 + 80#64), ()) kMid) m' →
      wp Γ Q X (kAfterLoad ld) m')
    (hkMid : ∀ m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
        (Arg.var (scrPtr + 32#64), Arg.var (scrPtr + 32#64),
          Arg.var (scrPtr + 64#64 + 80#64 + 24#64), ()) kAfterMag) m' →
      wp Γ Q X (kMid ()) m')
    (hkAfterMag : ∀ m',
      wp Γ Q X (.group (sig := [[]])
        (fun _ => .cons (fun _ => eStop) .nil) (fun Js => eCheck Js)) m' →
      wp Γ Q X (kAfterMag ()) m')
    (heCheck : ∀ (Js : Tup Cont [[]]) m',
      (∃ v, loadVal m' i64 (scrPtr + 32#64) = some v ∧ (v = 0#64 → Js.1 () m') ∧
        (v ≠ 0#64 → ∃ v', loadVal m' i64 (scrPtr + 32#64 + 8#64) = some v' ∧
          (BitVec.sle v' stopExp = true → Js.1 () m') ∧
          (BitVec.sle v' stopExp = false → (maxK.ule k = true → Js.1 () m') ∧
            (maxK.ule k = false → wp Γ Q X eCont m')))) →
      wp Γ Q X (eCheck Js) m')
    (heStop : ∀ m',
      wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "mag_set_ui_lower"
        (Arg.var (scrPtr + 48#64), Arg.var (2#64 * k + 1#64), ()) kS1) m' →
      wp Γ Q X eStop m')
    (hS1 : ∀ m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_div"
        (Arg.var (scrPtr + 32#64), Arg.var (scrPtr + 32#64),
          Arg.var (scrPtr + 48#64), ()) kS2) m' →
      wp Γ Q X (kS1 ()) m')
    (hS2 : ∀ m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
        (Arg.var (scrPtr + 64#64 + 160#64 + 24#64), Arg.var (scrPtr + 64#64 + 160#64 + 24#64),
          Arg.var (scrPtr + 32#64), ()) fun _ => .jump Jbrk (Arg.var 1#64, Arg.var k, ())) m' →
      wp Γ Q X (kS2 ()) m')
    (hCont : ∀ (st1 : PoolState) (vpwr1 : ArbVal) (vtb : Option Rat) (mL2 : Mem 64),
      k.toNat < maxK.toNat → (2#64 * k + 1#64).toInt = (2 * k.toNat + 1 : Int) →
      st1.Wf → stL.Extends st1 → vpwr1.contains (CReal.ofRat (bx.mid ^ (2 * k.toNat + 1))) →
      (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 264#64) (scrCap - 264) ⋆
        ArbAt st1 (scrPtr + 64#64 + 40#64) vx2 ⋆ ArbAt st1 (scrPtr + 64#64 + 80#64) vpwr1 ⋆
        ArbAt st1 (scrPtr + 64#64 + 160#64) vsum ⋆ MagAt (scrPtr + 16#64) (some bx.rad) ⋆
        MagAt (scrPtr + 32#64) vtb ⋆ MagSlot scrPtr ⋆ MagSlot (scrPtr + 48#64) ⋆
        ArbSlot (scrPtr + 64#64) ⋆ ArbSlot (scrPtr + 64#64 + 120#64) ⋆ ArbSlot res ⋆
        ArbUnaryRest st1 res x (.ball bx) ⋆ R) mL2 → wp Γ Q X eCont mL2) :
    wp Γ Q X eIter ml := by
  let mw := scrPtr; let w := scrPtr + 64#64
  refine heIter ml ?_
  have hpwNeX2 : w + 80#64 ≠ w + 40#64 := arbAt_ne_arbAt_t
    (by framecalc using hml : (ArbAt stL (w + 80#64) vpwr ⋆ ArbAt stL (w + 40#64) vx2 ⋆ _) ml)
  have hmMul : (ArbBinPre stL (w + 80#64) (w + 80#64) (w + 40#64) vpwr vx2 ⋆
      ArbCtxPtrs ctx poolPtr stL (scrPtr + 264#64) (scrCap - 264) ⋆
      ArbAt stL (w + 160#64) vsum ⋆ MagAt (mw + 16#64) (some bx.rad) ⋆
      MagSlot mw ⋆ MagSlot (mw + 32#64) ⋆ MagSlot (mw + 48#64) ⋆
      ArbSlot w ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot res ⋆
      ArbUnaryRest stL res x (.ball bx) ⋆ R) ml := by
    unfold ArbBinPre; simp only [↓reduceIte, hpwNeX2]; framecalc using hml
  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 264#64, stL, scrCap - 264, vpwr, vx2, _, hwfL,
    by framecalc using hmMul, fun ok1 st1 vpwr1 mL1 _ hwf1 hExt1 => ?_⟩
  constructor
  · intro h1 hmulP _ hmL1; subst h1; dsimp only
    fbranch h0' hne'; · exact absurd h0' (by decide)
    have h := binLeft hpwNeX2 (by framecalc using hmL1 :
      (ArbBinRest st1 (w + 80#64) (w + 80#64) (w + 40#64) vpwr vx2 ⋆ _) mL1)
    have h := monoArb hExt1 (by framecalc using h : (ArbAt stL (w + 160#64) vsum ⋆ _) mL1)
    have hmL1r := monoRest hExt1 (by framecalc using h : (ArbUnaryRest stL res x _ ⋆ _) mL1)
    have hpwr1In : vpwr1.contains (CReal.ofRat (bx.mid ^ (2 * k.toNat + 1))) := by
      have h := hmulP _ _ hpwrIn hx2In trivial; dsimp only at h
      rw [← CReal.ofRat_mul, ← Rat.mul_assoc, ← Rat.pow_succ, ← Rat.pow_succ] at h
      rwa [rat_pow_add_two bx.mid hk1]
    obtain ⟨_, _, _, hmL1U⟩ := arbCtxPtrs_unpack (by framecalc using hmL1r :
      (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 264#64) (scrCap - 264) ⋆ _) mL1)
    refine heAfterMul mL1 ?_; wp_unfold
    refine ⟨poolPtr, loadVal_cell64 (by framecalc using hmL1U), hkAfterLoad poolPtr mL1 ?_⟩
    refine wp_arb_bound_abs hGetMag hMagAdd hwf1 hpwr1In (by framecalc using hmL1U)
      hkMid fun vtb mL2 htb _ hmL2 => ?_
    have htbPow : magLe (some (bx.mid.abs ^ (2 * k.toNat + 1))) vtb := by
      rwa [arbTrans_rat_abs_pow] at htb
    have hmL2C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hmL2 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 264#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 264)) ⋆
        BiPool.At poolPtr st1 ⋆ region (scrPtr + 264#64) (scrCap - 264) ⋆ _) mL2)
    let d : BitVec 64 := 2#64 * k + 1#64
    have hdN : d.toNat = 2 * k.toNat + 1 := by
      dsimp only [d]; rw [BitVec.toNat_add, BitVec.toNat_mul,
        show (2#64 : BitVec 64).toNat = 2 from rfl, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hdI : d.toInt = (2 * k.toNat + 1 : Int) := by
      rw [bv64_toInt_eq_toNat_of_lt (by omega), hdN]; omega
    obtain ⟨tbm, tbe, hwfTb, hvalTb, hldTb0, hldTb1⟩ := MagReads.load_pair
      (MagReads.of_magAt (by framecalc using hmL2C : (MagAt (mw + 32#64) vtb ⋆ _) mL2))
    refine hkAfterMag mL2 ?_; refine wp_join0_same True ?_ ?_
    · intro _ _; dsimp only [Blocks.get_here]
      refine heStop mL2 ?_; refine wp_call_spec hMagUiLo ?_; dsimp only [vals, Arg.val]
      refine ⟨_, by framecalc using hmL2C, fun vden mL3 hden hmL3 => ?_⟩
      dsimp only; refine hS1 mL3 ?_
      refine wp_mag_div_reads hMagDiv (MagReads.of_magAt (by framecalc using hmL3))
        (MagReads.of_magAt (by framecalc using hmL3))
        (toMagSlot (by framecalc using hmL3 : (MagAt (mw + 32#64) vtb ⋆ _) mL3))
        fun vrem mL4 hrem hmL4 => ?_
      refine hS2 mL4 (wp_arb_widen_rad hMagAdd (MagReads.of_magAt (by framecalc using hmL4))
        (by framecalc using hmL4) fun vsum' mL5 hadd hnone hind hmL5 => ?_)
      have hremGe : magLe (some (bx.mid.abs ^ (2 * k.toNat + 1) /
          ((2 * k.toNat + 1 : Nat) : Rat))) vrem :=
        magLe_div_ui_lower (Rat.pow_nonneg Rat.abs_nonneg) (by omega) htbPow
          (by rwa [hdN] at hden)
          (magWord_val_nonneg_opt (by framecalc using hmL3 : (MagAt (mw + 48#64) vden ⋆ _) mL3))
          hrem
      have htail := cAtanHalf_ofRat_tail_staged hmidHalf hk1
      have hsumAtan : vsum'.contains (cAtan (CReal.ofRat bx.mid)) := by
        rw [cAtan_ofRat_half_eq hmidHalf]
        have h := arb_widen_ball_rad hsumIn hadd hnone hind
          (δ := cAtanHalf (CReal.ofRat bx.mid) - CReal.ofRat (atanPartialSum bx.mid k.toNat))
          (fun e he => by
            rw [he] at hremGe; simp only [magLe] at hremGe
            have htLe : CReal.ofRat (bx.mid.abs ^ (2 * k.toNat + 1) /
                ((2 * k.toNat + 1 : Nat) : Rat)) ≤ CReal.ofRat e :=
              (CReal.ofRat_le_iff _ _).mpr hremGe
            rw [CReal.ofRat_sub, CReal.ofRat_add] at htail; rw [CReal.ofRat_neg]; grind)
        rwa [arbTrans_creal_add_sub] at h
      have h := toMagSlot (by framecalc using hmL5 : (MagAt (mw + 32#64) _ ⋆ _) mL5)
      have h := toMagSlot (by framecalc using h : (MagAt (mw + 48#64) _ ⋆ _) mL5)
      have h := toArbSlot (by framecalc using h : (ArbAt st1 (w + 40#64) _ ⋆ _) mL5)
      have h := toArbSlot (by framecalc using h : (ArbAt st1 (w + 80#64) _ ⋆ _) mL5)
      wp_unfold; exact hJbrk 1#64 k mL5 ⟨st1, vsum', hwf1, PoolState.Extends.trans hExtL hExt1,
        Or.inr rfl, fun _ => hsumAtan, by simp only [↓reduceIte]; framecalc using h⟩
    intro Js hJstop; refine heCheck (Js, ()) mL2 ?_
    refine ⟨tbm, hldTb0, fun _ => hJstop trivial, fun _ =>
      ⟨tbe, hldTb1, fun _ => hJstop trivial, fun _ =>
        ⟨fun _ => hJstop trivial, fun hule => ?_⟩⟩⟩
    have hkLt : k.toNat < maxK.toNat := by
      have hnot : ¬ maxK.toNat ≤ k.toNat := fun hle => by
        rw [BitVec.ule_iff_le.mpr hle] at hule; cases hule
      omega
    exact hCont st1 vpwr1 vtb mL2 hkLt hdI hwf1 hExt1 hpwr1In (by framecalc using hmL2C)
  · intro h0 hmL1; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
    have h := binLeft hpwNeX2 (by framecalc using hmL1 :
      (ArbBinRest st1 (w + 80#64) (w + 80#64) (w + 40#64) vpwr vx2 ⋆ _) mL1)
    have h := monoRest hExt1 (by framecalc using h : (ArbUnaryRest stL res x _ ⋆ _) mL1)
    have h := toMagSlot (by framecalc using h : (MagAt (mw + 16#64) _ ⋆ _) mL1)
    have h := toArbSlot (by framecalc using h : (ArbAt st1 (w + 40#64) _ ⋆ _) mL1)
    have h := toArbSlot (by framecalc using h : (ArbAt stL (w + 160#64) _ ⋆ _) mL1)
    wp_unfold; exact hJbrk 0#64 k mL1 ⟨st1, .indet, hwf1, PoolState.Extends.trans hExtL hExt1,
      Or.inl rfl, fun h => absurd h (by decide),
      by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
         have hc := atanSmallSlots_to_region mw w mL1 (by framecalc using h)
         framecalc using hc⟩

theorem arb_atan_small_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec)
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec) (hMagSet : Γ.Has "mag_set" magSetSpec)
    (hArfZeroCheck : Γ.Has "arf_is_zero" arfIsZeroReadsSpec)
    (hArfZero : Γ.Has "arf_zero" arfZeroSpec) (hArfSet : Γ.Has "arf_set" arfSetAliasSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec) (hMul : Γ.Has "arb_mul" arbMulFullSpec)
    (hSet : Γ.Has "arb_set" arbSetFullSpec) (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hMagUiLo : Γ.Has "mag_set_ui_lower" magSetUiLowerSpec) (hMagDiv : Γ.Has "mag_div" magDivSpec)
    (hDivSi : Γ.Has "arb_div_si" arbDivSiFullSpec) (hSub : Γ.Has "arb_sub" arbSubFullSpec)
    (hAdd : Γ.Has "arb_add" arbAddFullSpec) (hSetRnd : Γ.Has "arb_set_round" arbSetRoundFullSpec) :
    ∀ xs m Q X, arbAtanSmallFullSpec xs m Q X → Func.wp Γ arb_atan_small.body xs m Q X := by
  rintro ⟨ctx, res, x, prec, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hprec, hm, hQ⟩
  have hprec : prec.toNat ≤ 2 ^ 28 := hprec _ rfl
  dsimp only [Func.wp, arb_atan_small, arb_atan_small_body]
  obtain ⟨hrx, hmSlot0⟩ :=
    arbUnaryPre_extract (by framecalc using hm : (ArbUnaryPre st res x vx ⋆ _) m)
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hnf hf
  · refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbUnaryRest st res x vx ⋆ R,
      hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
          rfl (fun _ _ _ => trivial) (fun h => by cases h) (by framecalc using hm1)⟩
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => simp [ArbVal.isFinite] at hf
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine wp_arb_alloc_two_or_fail hAlloc (sz1 := 64) (sz2 := 200) (n2 := 5#64)
    ?_ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by framecalc using hm) ?_ ?_
  · rfl
  · intro mF hmF
    have hmS := (arbUnaryPre_extract (by framecalc using hmF : (ArbUnaryPre st res x _ ⋆ _) mF)).2
    wp_unfold; exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (by framecalc using hmS)
  intro m2 _ _ _ h264Le hp1Nz hp2Nz hm2; let mw := scrPtr; let w := scrPtr + 64#64
  have hm2M := arbTrans_region_to_magSlots_sep 4 (by decide)
    (by framecalc using hm2 : (region mw 64 ⋆ _) m2)
  have hm2A := arbTrans_region_to_arbSlots_sep 5 (by decide)
    (by framecalc using hm2M : (region w 200 ⋆ _) m2)
  simp only [arbTrans_magSlots, arbTrans_arbSlots, BitVec.add_assoc] at hm2A
  obtain ⟨hcap2, hpos2, hfit2, hm2U⟩ := arbCtxPtrs_unpack
    (by framecalc using hm2A : (ArbCtxPtrs ctx poolPtr st (scrPtr + 264#64) (scrCap - 264) ⋆ _) m2)
  obtain ⟨⟨_, _, ⟨rfl, rfl⟩, hrfx2, hrmx2⟩, _⟩ :=
    arbUnaryPre_extract (by framecalc using hm2U : (ArbUnaryPre st res x _ ⋆ _) m2)
  wp_unfold; rw [show BitVec.signExtend 64 (2 : BitVec 32) * (40 : BitVec 64) = 80#64 by decide,
    show BitVec.signExtend 64 (4 : BitVec 32) * (40 : BitVec 64) = 160#64 by decide]
  refine ⟨poolPtr, loadVal_cell64 (by framecalc using hm2U), ?_⟩
  refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, _, hwf, hrfx2, by framecalc using hm2U, fun vam m3 ham _ hm3 => ?_⟩
  dsimp only
  obtain ⟨amMan, amExp, hwfAm, hvalAm, hldAm0, hldAm1⟩ :=
    MagReads.load_pair (MagReads.of_magAt (by framecalc using hm3 : (MagAt mw vam ⋆ _) m3))
  refine wp_join0_same
    (amMan = 0#64 ∨ amExp.toInt < 0 ∨ (amExp.toInt = 0 ∧ amMan.toNat ≤ magLimbMin))
    ?_ ?_; rotate_left
  · intro _ hJok
    refine ⟨amMan, hldAm0, ?_⟩; fbranch hmNz hm0; rotate_left; · wp_unfold; exact hJok (Or.inl hm0)
    refine wp_join0_same
      (amMan ≠ 0#64 ∧ (0 < amExp.toInt ∨ (amExp.toInt = 0 ∧ magLimbMin < amMan.toNat))) ?_ ?_
    · intro _ _; dsimp only [Blocks.get_here]
      have hm3C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm3 :
        (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 264#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 264)) ⋆
          BiPool.At poolPtr st ⋆ region (scrPtr + 264#64) (scrCap - 264) ⋆ _) m3)
      have hS := (arbUnaryPre_extract (by framecalc using hm3C : (ArbUnaryPre st res x _ ⋆ _) m3)).2
      refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
      refine ⟨st, _, hwf, by framecalc using hS, fun m4 hm4 => by
        dsimp only
        have hm4s := toMagSlot (by framecalc using hm4 : (MagAt mw _ ⋆ _) m4)
        have hm4R := atanSmallSlots_to_region mw w m4 (by framecalc using hm4s)
        obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := 64) (sz2 := 200)
          hcap58 hscrPos hscrFit h264Le (by framecalc using hm4R :
            (ArbCtxPtrs ctx poolPtr st (scrPtr + 264#64) (scrCap - 264) ⋆
              region scrPtr 64 ⋆ region (scrPtr + 64#64) 200 ⋆ _) m4)
        wp_unfold; exact ⟨hok1, hok2, (hQ 1#64 st .indet _ (Or.inr rfl) hwf
          (PoolState.Extends.refl st)).1 rfl (fun _ _ _ => trivial) (fun h => by cases h)
          (by framecalc using hctxF)⟩⟩
    intro _ hJbig
    have h0sext : (BitVec.signExtend 64 (0 : BitVec 32)).toInt = 0 := by decide
    wp_unfold; refine ⟨amExp, hldAm1, ?_⟩; fbranch hePos heLe0; · exact hJbig ⟨hmNz, Or.inl hePos⟩
    refine ⟨amExp, hldAm1, ?_⟩; fbranch heEq0 heNe0; rotate_left
    · have hne0 : amExp.toInt ≠ 0 := fun h => heNe0 (BitVec.eq_of_toInt_eq (h.trans h0sext.symm))
      exact hJok (Or.inr (Or.inl (by omega)))
    refine ⟨amMan, hldAm0, ?_⟩; fbranch hmGt hmLe
    · exact hJbig ⟨hmNz, Or.inr ⟨by rw [heEq0]; exact h0sext, hmGt⟩⟩
    · exact hJok (Or.inr (Or.inr ⟨by rw [heEq0]; exact h0sext, hmLe⟩))
  intro _ hAmHalf; dsimp only [Blocks.get_here]
  have hmidHalf : bx.mid.abs ≤ 1 / 2 := by
    have ⟨q, hqEq, hqLe⟩ := magWord_le_half_of_check hwfAm hAmHalf
    rw [← hvalAm, hqEq] at ham; exact Rat.le_trans ham hqLe
  obtain ⟨⟨_, _, ⟨rfl, rfl⟩, _, hrmx3⟩, _⟩ :=
    arbUnaryPre_extract (by framecalc using hm3 : (ArbUnaryPre st res x _ ⋆ _) m3)
  obtain ⟨xmR, xeR, hwfR, hvalR, hldr0, hldr1⟩ := MagReads.load_pair hrmx3
  wp_unfold; rw [show BitVec.signExtend 64 (1 : BitVec 32) * (16 : BitVec 64) = 16#64 by decide]
  refine wp_call_spec hMagSet ?_; dsimp only [vals, Arg.val]
  refine ⟨xmR, xeR, _, hldr0, hldr1, hwfR, by framecalc using hm3, fun m4 hm4 => ?_⟩
  dsimp only; rw [hvalR] at hm4
  obtain ⟨⟨_, _, ⟨rfl, rfl⟩, hrfx4, _⟩, _⟩ :=
    arbUnaryPre_extract (by framecalc using hm4 : (ArbUnaryPre st res x _ ⋆ _) m4)
  refine wp_call_spec hArfZeroCheck ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, hwf, hrfx4, ?_⟩; dsimp only; fbranch hmid0 hmidNz
  · have hbm0 : bx.mid = 0 := by
      by_cases h : bx.mid = 0
      · exact h
      · simp only [ArfVal.finite.injEq, h, ↓reduceIte] at hmid0; exact absurd rfl hmid0
    have hm4C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm4 :
      (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 264#64) ⋆
        cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 264)) ⋆
        BiPool.At poolPtr st ⋆ region (scrPtr + 264#64) (scrCap - 264) ⋆ _) m4)
    have hm4s := arbTrans_magAt_to_slot_sep (by framecalc using hm4C : (MagAt mw _ ⋆ _) m4)
    exact atan_zero_mid_wp (sz1 := 64) (sz2 := 200) (xradPtr := mw + 16#64) (m4 := m4)
      (Extra := MagSlot mw ⋆ MagSlot (mw + 32#64) ⋆ MagSlot (mw + 48#64) ⋆ ArbSlot w ⋆
        ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ ArbSlot (w + 160#64))
      hArfZero hMagSet hcap58 hscrPos hscrFit h264Le hwf hbm0 (by framecalc using hm4s)
      (fun {P} {m'} hm' => atanSmallSlots_to_region mw w m' (by framecalc using hm'))
      (fun _ h => by
        wp_unfold; rw [show BitVec.signExtend 64 (1 : BitVec 32) * 16 = 16#64 by decide]
        exact h) hQ
  -- Non-zero midpoint: set up `w[0] = {x->mid, 0}`, `w[1] = x2`, `sum = w[0]`, `pwr = w[0]`
  have hm4C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hm4 :
    (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 264#64) ⋆
      cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 264)) ⋆
      BiPool.At poolPtr st ⋆ region (scrPtr + 264#64) (scrCap - 264) ⋆ _) m4)
  wp_unfold; refine wp_arb_copy_mid_to_fresh hArfSet hMagZero hwf
    (by framecalc using hm4C) fun m5 hm5 => ?_
  have hw10 : w + 40#64 ≠ w := arbSlot_ne_arbAt_t
    (by framecalc using hm5 : (ArbSlot (w + 40#64) ⋆ ArbAt st w _ ⋆ _) m5)
  have hm5Mul := arbTrans_arbBinPre_self_disj_sep hw10 (by framecalc using hm5 :
    (ArbSlot (w + 40#64) ⋆ ArbAt st w (.ball (RatBall.point bx.mid)) ⋆ _) m5)
  wp_unfold
  rw [show BitVec.signExtend 64 (1 : BitVec 32) * (40 : BitVec 64) = 40#64 by decide]
  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 264#64, st, scrCap - 264, .ball (RatBall.point bx.mid),
    .ball (RatBall.point bx.mid), _, hwf, by framecalc using hm5Mul,
    fun ok0 st0 vx2 m6 _ hwf0 hExt0 => ?_⟩
  constructor
  · intro h1 hmul _ hm6; subst h1; dsimp only
    have h := arbTrans_arbBinRest_self_disj_sep hw10
      (by framecalc using hm6 : (ArbBinRest st0 (w + 40#64) w w _ _ ⋆ _) m6)
    have hm6r := monoRest hExt0 (by framecalc using h : (ArbUnaryRest st res x _ ⋆ _) m6)
    have hvx2 : vx2.contains (CReal.ofRat (bx.mid * bx.mid)) := by
      have h := hmul _ _ (CReal.inBall_point bx.mid) (CReal.inBall_point bx.mid) trivial
      dsimp only at h; rwa [← CReal.ofRat_mul] at h
    have hw40 : w + 160#64 ≠ w :=
      arbSlot_ne_arbAt_t (by framecalc using hm6r : (ArbSlot (w + 160#64) ⋆ ArbAt st0 w _ ⋆ _) m6)
    have hm6S4 := arbUnaryPre_of_disj hw40
      (by framecalc using hm6r : (ArbSlot (w + 160#64) ⋆ ArbAt st0 w _ ⋆ _) m6)
    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st0, .ball (RatBall.point bx.mid), _, hwf0, by framecalc using hm6S4, fun m7 hm7 => ?_⟩
    dsimp only
    have hm7u := restDisj hw40 (by framecalc using hm7 : (ArbUnaryRest st0 (w + 160#64) w _ ⋆ _) m7)
    have hw20 : w + 80#64 ≠ w :=
      arbSlot_ne_arbAt_t (by framecalc using hm7u : (ArbSlot (w + 80#64) ⋆ ArbAt st0 w _ ⋆ _) m7)
    have hm7S2 := arbUnaryPre_of_disj hw20
      (by framecalc using hm7u : (ArbSlot (w + 80#64) ⋆ ArbAt st0 w _ ⋆ _) m7)
    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
    refine ⟨st0, .ball (RatBall.point bx.mid), _, hwf0, by framecalc using hm7S2, fun m8 hm8 => ?_⟩
    dsimp only
    have hm8u := restDisj hw20 (by framecalc using hm8 : (ArbUnaryRest st0 (w + 80#64) w _ ⋆ _) m8)
    let maxK : BitVec 64 := 2#64 * prec + 32#64
    have hmaxKN : maxK.toNat = 2 * prec.toNat + 32 := by
      dsimp only [maxK]; rw [BitVec.toNat_add, BitVec.toNat_mul,
        show (2#64 : BitVec 64).toNat = 2 from rfl, show (32#64 : BitVec 64).toNat = 32 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    wp_unfold; refine wp_join_vars2
      (fun okB _kB mB => AtanSmallBreak ctx poolPtr scrPtr res x st0 scrCap bx R okB mB)
      ?_ ?_; rotate_left
    · intro Jbrk hJbrk
      refine wp_loop_group
        (AtanSmallLoop ctx poolPtr scrPtr res x maxK st0 scrCap bx vx2 R) ?_ ?_
      · rintro L _ ⟨ok, k, ⟨⟩⟩ ml hBack ⟨stL, vpwr, vsum, hwfL, hExtL, hok01, hk1, hkLe, rfl,
          hinvL, hml⟩
        dsimp only [Blocks.get_here]
        fbranch hokNz hok0; rotate_left
        · change ok = 0#64 at hok0; subst hok0
          simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hml
          wp_unfold; exact hJbrk 0#64 k ml ⟨stL, .indet, hwfL, hExtL, Or.inl rfl,
            fun h => absurd h (by decide),
            by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hml⟩
        have hok1 : ok = 1#64 := hok01.resolve_left hokNz
        subst hok1; simp only [↓reduceIte] at hml
        obtain ⟨hx2In, hpwrIn, hsumIn⟩ := hinvL rfl
        have hs1_40 : BitVec.signExtend 64 (1 : BitVec 32) * (40 : BitVec 64) = 40#64 := by decide
        have hs2_16 : BitVec.signExtend 64 (2 : BitVec 32) * (16 : BitVec 64) = 32#64 := by decide
        have hs3_16 : BitVec.signExtend 64 (3 : BitVec 32) * (16 : BitVec 64) = 48#64 := by decide
        have hs3_40 : BitVec.signExtend 64 (3 : BitVec 32) * (40 : BitVec 64) = 120#64 := by decide
        refine atan_small_loop_iter (wp_ := prec + 20#64) (k := k)
          (stopExp := BitVec.signExtend 64 (0 : BitVec 32) - (prec + 12#64))
          hMul hGetMag hMagAdd hMagUiLo hMagDiv
          hmidHalf hprec hcap2 hpos2 hfit2 hmaxKN hwfL hExtL hk1 hkLe hx2In hpwrIn hsumIn
          hml hJbrk
          (fun _ h => by wp_unfold; rw [hs1_40]; exact h) (fun _ h => h)
          (fun _ _ h => by wp_unfold; rw [hs2_16]; exact h)
          (fun _ h => by wp_unfold; rw [hs2_16]; exact h) (fun _ h => by wp_unfold; exact h)
          (fun _ _ h => by wp_unfold; rw [hs2_16]; exact h)
          (fun _ h => by wp_unfold; rw [hs3_16]; exact h)
          (fun _ h => by wp_unfold; rw [hs2_16, hs3_16]; exact h)
          (fun _ h => by wp_unfold; rw [hs2_16]; exact h)
          (fun st1 vpwr1 vtb mL2 hkLt hdI hwf1 hExt1 hpwr1In hmL2C =>
            atan_small_cont_step (w := w) (prec_toNat := prec.toNat) hDivSi hSub hAdd rfl
              hk1 hkLt hmaxKN hprec hdI hwf1 hExtL hExt1 hx2In hpwr1In hsumIn hmL2C hBack
              (fun _ h => by rw [hs3_40]; exact h)
              (fun _ _ h => by wp_unfold; rw [hs3_40]; exact h)
              (fun _ _ h => by wp_unfold; rw [hs3_40]; exact h))
      · intro L hL; wp_unfold
        have hm8s := arbTrans_magAt_to_slot_sep (by framecalc using hm8u : (MagAt mw _ ⋆ _) m8)
        have hm8s := arbTrans_arbAt_to_slot_sep (by framecalc using hm8s : (ArbAt st0 w _ ⋆ _) m8)
        exact hL maxK.toNat (1#64, 1#64, ()) m8 ⟨st0, .ball (RatBall.point bx.mid),
          .ball (RatBall.point bx.mid), hwf0, PoolState.Extends.refl st0, Or.inr rfl,
          by decide, by dsimp only; rw [hmaxKN, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
          by dsimp only; rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
          fun _ => ⟨hvx2,
            by dsimp only; rw [show 2 * (1#64 : BitVec 64).toNat - 1 = 1 by decide, Rat.pow_one]
               exact CReal.inBall_point _,
            by dsimp only; rw [show (1#64 : BitVec 64).toNat = 1 from rfl, atanPartialSum_one]
               exact CReal.inBall_point _⟩,
          by simp only [↓reduceIte]; framecalc using hm8s⟩
    intro _ okB _kB mB ⟨stB, vsum, hwfB, hExtB, hokB01, hsumAtan, hmB⟩
    dsimp only [Blocks.get_here]
    have hExtAll0 := PoolState.Extends.trans hExt0 hExtB
    refine wp_arb_widen_round_exit (sz1 := 64) (sz2 := 200) hMagAdd hSetRnd
      hcap58 hscrPos hscrFit h264Le hwfB hExtAll0 hokB01
      (fun {P} {m'} hm' => atanSmallSlots_to_region mw w m' (by framecalc using hm'))
      (fun vsumW hadd hnone hind h1 r hr => by
        have hlip := cAtan_lipschitz_staged bx.rad_nonneg (x := r) (y := CReal.ofRat bx.mid) (by
          obtain ⟨h1', h2'⟩ := hr; grind)
        have h := arb_widen_ball_rad (hsumAtan h1) hadd hnone hind
          (δ := cAtan r - cAtan (CReal.ofRat bx.mid)) (fun e he => by cases he; exact hlip)
        rwa [arbTrans_creal_add_sub] at h)
      hmB
      (fun _ _ h => by wp_unfold; exact h)
      (fun rc stF vres mF h01 hwfF hExtF =>
        ⟨fun h1 hinc hmF => (hQ rc stF vres mF h01 hwfF hExtF).1 h1
            (fun r hr _ => hinc r hr) (fun _ _ _ _ => trivial) hmF,
          (hQ rc stF vres mF h01 hwfF hExtF).2⟩)
  · intro h0 hm6; subst h0; dsimp only
    have h := arbTrans_arbBinRest_self_disj_sep hw10
      (by framecalc using hm6 : (ArbBinRest st0 (w + 40#64) w w _ _ ⋆ _) m6)
    have hm6r := monoRest hExt0 (by framecalc using h : (ArbUnaryRest st res x _ ⋆ _) m6)
    exact atan_small_mul_fail_wp hSet hcap58 hscrPos hscrFit h264Le hwf0 hExt0
      (by framecalc using hm6r) (fun _ h => by wp_unfold; exact h) hQ

/-! ## 2. `arb_atan_wp` & `arb_const_pi_wp` (`36`–`37`) -/

private theorem atanSlots_to_region (mw w : BitVec 64) {P : Mem 64 → Prop} (m' : Mem 64)
    (hm' : (MagSlot mw ⋆ MagSlot (mw + 16#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆
      ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆ P) m') :
    (region mw 32 ⋆ region w 160 ⋆ P) m' := by
  have h1 := arbTrans_magSlots_to_region_sep 2 (by decide)
    (by simp only [arbTrans_magSlots]; framecalc using hm' : (arbTrans_magSlots mw 2 ⋆ _) m')
  have h2 := arbTrans_arbSlots_to_region_sep 4 (by decide)
    (by simp only [arbTrans_arbSlots, BitVec.add_assoc]; framecalc using h1 :
      (arbTrans_arbSlots w 4 ⋆ _) m')
  framecalc using h2

private theorem atan_halve_step_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {stL : PoolState} {ctx poolPtr scrPtr w res x wp_ : BitVec 64} {scrCap : Nat}
    {bx : RatBall} {vw : ArbVal} {t : CReal} {R : Mem 64 → Prop} {mL2 : Mem 64}
    (hSqr : Γ.Has "arb_sqr" arbSqrFullSpec) (hAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hSqrt : Γ.Has "arb_sqrt" arbSqrtFullSpec) (hDiv : Γ.Has "arb_div" arbDivFullSpec)
    (hwfL : stL.Wf) (htIn : vw.contains t)
    (hmL2s : (ArbCtxPtrs ctx poolPtr stL (scrPtr + 192#64) (scrCap - 192) ⋆
      ArbAt stL w vw ⋆ ArbSlot (w + 40#64) ⋆ ArbAt stL (w + 80#64) (.ball (RatBall.point 1)) ⋆
      ArbSlot (w + 120#64) ⋆ MagAt scrPtr (some bx.rad) ⋆
      MagSlot (scrPtr + 16#64) ⋆ ArbSlot res ⋆ ArbUnaryRest stL res x (.ball bx) ⋆ R) mL2)
    {J : Cont [i64]} {eBody k1 k2 k3 k4 : Expr Val Cont rs}
    (heBody : ∀ m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "arb_sqr"
        (Arg.var ctx, Arg.var (w + 40#64), Arg.var w, Arg.var wp_, ()) fun r1 =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r1.1) (Arg.imm 0#64))
          fun c1 => Expr.jnz (Arg.var c1.1) (.jump J (Arg.imm 0#64, ())) k1) m' →
      wp Γ Q X eBody m')
    (hk1 : ∀ m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_add"
        (Arg.var ctx, Arg.var (w + 120#64), Arg.var (w + 80#64),
          Arg.var (w + 40#64), Arg.var wp_, ()) fun r2 =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r2.1) (Arg.imm 0#64))
          fun c2 => Expr.jnz (Arg.var c2.1) (.jump J (Arg.imm 0#64, ())) k2) m' →
      wp Γ Q X k1 m')
    (hk2 : ∀ m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "arb_sqrt"
        (Arg.var ctx, Arg.var (w + 120#64), Arg.var (w + 120#64), Arg.var wp_, ()) fun r3 =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r3.1) (Arg.imm 0#64))
          fun c3 => Expr.jnz (Arg.var c3.1) (.jump J (Arg.imm 0#64, ())) k3) m' →
      wp Γ Q X k2 m')
    (hk3 : ∀ m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_add"
        (Arg.var ctx, Arg.var (w + 120#64), Arg.var (w + 80#64),
          Arg.var (w + 120#64), Arg.var wp_, ()) fun r4 =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r4.1) (Arg.imm 0#64))
          fun c4 => Expr.jnz (Arg.var c4.1) (.jump J (Arg.imm 0#64, ())) k4) m' →
      wp Γ Q X k3 m')
    (hk4 : ∀ m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_div"
        (Arg.var ctx, Arg.var w, Arg.var w, Arg.var (w + 120#64), Arg.var wp_, ()) fun r5 =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var r5.1) (Arg.imm 0#64))
          fun c5 => Expr.jnz (Arg.var c5.1) (.jump J (Arg.imm 0#64, ()))
            (.jump J (Arg.imm 1#64, ()))) m' → wp Γ Q X k4 m')
    (hJn : ∀ okN mN, (∃ (stN : PoolState) (vw' : ArbVal),
      stN.Wf ∧ stL.Extends stN ∧ (okN = 0#64 ∨ okN = 1#64) ∧
      (okN = 1#64 → vw'.contains (atanHalveRef t)) ∧
      ((if okN = 1#64 then
          ArbAt stN w vw' ⋆ ArbSlot (w + 40#64) ⋆
          ArbAt stN (w + 80#64) (.ball (RatBall.point 1)) ⋆
          ArbSlot (w + 120#64) ⋆ MagAt scrPtr (some bx.rad) ⋆ MagSlot (scrPtr + 16#64)
        else region scrPtr 32 ⋆ region w 160) ⋆
        ArbCtxPtrs ctx poolPtr stN (scrPtr + 192#64) (scrCap - 192) ⋆
        ArbSlot res ⋆ ArbUnaryRest stN res x (.ball bx) ⋆ R) mN) → J (okN, ()) mN) :
    wp Γ Q X eBody mL2 := by
  refine heBody mL2 ?_
  have hFail : ∀ (stN : PoolState) (mN : Mem 64), stN.Wf → stL.Extends stN →
      (MagSlot scrPtr ⋆ MagSlot (scrPtr + 16#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆
        ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆
        ArbCtxPtrs ctx poolPtr stN (scrPtr + 192#64) (scrCap - 192) ⋆
        ArbSlot res ⋆ ArbUnaryRest stN res x (.ball bx) ⋆ R) mN →
      wp Γ Q X (Expr.jump J (Arg.imm 0#64, ())) mN := fun stN mN hwfN hExtN hmN => by
    wp_unfold; exact hJn 0#64 mN ⟨stN, .indet, hwfN, hExtN, Or.inl rfl,
      fun h => absurd h (by decide),
      by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
         have hc := atanSlots_to_region scrPtr w mN (by framecalc using hmN)
         framecalc using hc⟩
  have hw10 : w + 40#64 ≠ w :=
    arbSlot_ne_arbAt_t (by framecalc using hmL2s : (ArbSlot (w + 40#64) ⋆ ArbAt stL w vw ⋆ _) mL2)
  have hmU1 := arbUnaryPre_of_disj hw10
    (by framecalc using hmL2s : (ArbSlot (w + 40#64) ⋆ ArbAt stL w vw ⋆ _) mL2)
  refine wp_call_spec hSqr ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 192#64, stL, scrCap - 192, vw, _, hwfL, by framecalc using hmU1,
    fun ok1 st1 vw1 mS1 _ hwf1 hExt1 => ?_⟩
  constructor
  · intro h1 hsq _ hmS1; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
    have h := restDisj hw10 (by framecalc using hmS1 : (ArbUnaryRest st1 (w + 40#64) w vw ⋆ _) mS1)
    have h := monoArb hExt1 (by framecalc using h : (ArbAt stL (w + 80#64) _ ⋆ _) mS1)
    have hmS1r := monoRest hExt1 (by framecalc using h : (ArbUnaryRest stL res x _ ⋆ _) mS1)
    have hw32 : w + 120#64 ≠ w + 80#64 := arbSlot_ne_arbAt_t
      (by framecalc using hmS1r : (ArbSlot (w + 120#64) ⋆ ArbAt st1 (w + 80#64) _ ⋆ _) mS1)
    have hw31 : w + 120#64 ≠ w + 40#64 := arbSlot_ne_arbAt_t
      (by framecalc using hmS1r : (ArbSlot (w + 120#64) ⋆ ArbAt st1 (w + 40#64) _ ⋆ _) mS1)
    have hw21 : w + 80#64 ≠ w + 40#64 := arbAt_ne_arbAt_t
      (by framecalc using hmS1r : (ArbAt st1 (w + 80#64) _ ⋆ ArbAt st1 (w + 40#64) _ ⋆ _) mS1)
    have hmB2 : (ArbBinPre st1 (w + 120#64) (w + 80#64) (w + 40#64) (.ball (RatBall.point 1)) vw1 ⋆
        ArbCtxPtrs ctx poolPtr st1 (scrPtr + 192#64) (scrCap - 192) ⋆ ArbAt st1 w vw ⋆
        MagAt scrPtr (some bx.rad) ⋆ MagSlot (scrPtr + 16#64) ⋆ ArbSlot res ⋆
        ArbUnaryRest st1 res x (.ball bx) ⋆ R) mS1 := by
      unfold ArbBinPre; simp only [hw32, hw31, hw21, ↓reduceIte]; framecalc using hmS1r
    refine hk1 mS1 ?_; refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 192#64, st1, scrCap - 192, .ball (RatBall.point 1), vw1, _,
      hwf1, by framecalc using hmB2, fun ok2 st2 vw3a mS2 _ hwf2 hExt2 => ?_⟩
    have hExt12 := PoolState.Extends.trans hExt1 hExt2
    constructor
    · intro h1 hadd1 _ hmS2; subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
      have h := binDisj hw32 hw31 hw21 (by framecalc using hmS2 :
        (ArbBinRest st2 (w + 120#64) (w + 80#64) (w + 40#64) _ _ ⋆ _) mS2)
      have h := monoArb hExt2 (by framecalc using h : (ArbAt st1 w _ ⋆ _) mS2)
      have hmS2r := monoRest hExt2 (by framecalc using h : (ArbUnaryRest st1 res x _ ⋆ _) mS2)
      have hmU3 := arbUnaryPre_of_eq (by framecalc using hmS2r : (ArbAt st2 (w + 120#64) _ ⋆ _) mS2)
      refine hk2 mS2 ?_; refine wp_call_spec hSqrt ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 192#64, st2, scrCap - 192, vw3a, _, hwf2,
        (fun _ h => by cases h), by framecalc using hmU3, fun ok3 st3 vw3b mS3 _ hwf3 hExt3 => ?_⟩
      have hExt13 := PoolState.Extends.trans hExt12 hExt3
      constructor
      · intro h1 hsqrt _ hmS3; subst h1; dsimp only
        fbranch h0' hne'; · exact absurd h0' (by decide)
        have h := restEq (by framecalc using hmS3 : (ArbUnaryRest st3 (w + 120#64) _ vw3a ⋆ _) mS3)
        have h := monoArb hExt3 (by framecalc using h : (ArbAt st2 w _ ⋆ _) mS3)
        have h := monoArb hExt3 (by framecalc using h : (ArbAt st2 (w + 80#64) _ ⋆ _) mS3)
        have hmS3r := monoRest hExt3 (by framecalc using h : (ArbUnaryRest st2 res x _ ⋆ _) mS3)
        have hmB4 : (ArbBinPre st3 (w + 120#64) (w + 80#64) (w + 120#64)
          (.ball (RatBall.point 1)) vw3b ⋆
          ArbCtxPtrs ctx poolPtr st3 (scrPtr + 192#64) (scrCap - 192) ⋆
          ArbAt st3 w vw ⋆ ArbAt st2 (w + 40#64) vw1 ⋆ MagAt scrPtr (some bx.rad) ⋆
          MagSlot (scrPtr + 16#64) ⋆ ArbSlot res ⋆ ArbUnaryRest st3 res x (.ball bx) ⋆ R) mS3 := by
          unfold ArbBinPre; simp only [hw32, ↓reduceIte]; framecalc using hmS3r
        refine hk3 mS3 ?_; refine wp_call_spec hAdd ?_; dsimp only [vals, Arg.val]
        refine ⟨poolPtr, scrPtr + 192#64, st3, scrCap - 192, .ball (RatBall.point 1), vw3b, _,
          hwf3, by framecalc using hmB4, fun ok4 st4 vw3c mS4 _ hwf4 hExt4 => ?_⟩
        have hExt14 := PoolState.Extends.trans hExt13 hExt4
        constructor
        · intro h1 hadd2 _ hmS4; subst h1; dsimp only
          fbranch h0' hne'; · exact absurd h0' (by decide)
          have h := binRight hw32
            (by framecalc using hmS4 : (ArbBinRest st4 (w + 120#64) (w + 80#64) _ _ _ ⋆ _) mS4)
          have h := monoArb hExt4 (by framecalc using h : (ArbAt st3 w _ ⋆ _) mS4)
          have hmS4r := monoRest hExt4 (by framecalc using h : (ArbUnaryRest st3 res x _ ⋆ _) mS4)
          have hw03 : w ≠ w + 120#64 := arbAt_ne_arbAt_t
            (by framecalc using hmS4r : (ArbAt st4 w vw ⋆ ArbAt st4 (w + 120#64) vw3c ⋆ _) mS4)
          have hmB5 : (ArbBinPre st4 w w (w + 120#64) vw vw3c ⋆
              ArbCtxPtrs ctx poolPtr st4 (scrPtr + 192#64) (scrCap - 192) ⋆
              ArbAt st4 (w + 80#64) (.ball (RatBall.point 1)) ⋆ ArbAt st2 (w + 40#64) vw1 ⋆
              MagAt scrPtr (some bx.rad) ⋆ MagSlot (scrPtr + 16#64) ⋆
              ArbSlot res ⋆ ArbUnaryRest st4 res x (.ball bx) ⋆ R) mS4 := by
            unfold ArbBinPre; simp only [↓reduceIte, hw03]; framecalc using hmS4r
          refine hk4 mS4 ?_; refine wp_call_spec hDiv ?_; dsimp only [vals, Arg.val]
          refine ⟨poolPtr, scrPtr + 192#64, st4, scrCap - 192, vw, vw3c, _, hwf4,
            by framecalc using hmB5, fun ok5 st5 vw' mS5 _ hwf5 hExt5 => ?_⟩
          have hExt15 := PoolState.Extends.trans hExt14 hExt5
          constructor
          · intro h1 hdiv _ hmS5; subst h1; dsimp only
            fbranch h0' hne'; · exact absurd h0' (by decide)
            have h := binLeft hw03
              (by framecalc using hmS5 : (ArbBinRest st5 w w (w + 120#64) vw vw3c ⋆ _) mS5)
            have h := monoArb hExt5 (by framecalc using h : (ArbAt st4 (w + 80#64) _ ⋆ _) mS5)
            have h := monoRest hExt5 (by framecalc using h : (ArbUnaryRest st4 res x _ ⋆ _) mS5)
            have h := toArbSlot (by framecalc using h : (ArbAt st2 (w + 40#64) _ ⋆ _) mS5)
            have h := toArbSlot (by framecalc using h : (ArbAt st5 (w + 120#64) _ ⋆ _) mS5)
            have h1t2Nn : (0 : CReal) ≤ 1 + t * t :=
              CReal.add_nonneg CReal.zero_lt_one.1 (CReal.sq_nonneg t)
            have hdenNe : 1 + cSqrt (1 + t * t) ≠ 0 := by
              have h0 := cSqrt_nonneg (1 + t * t); have := CReal.zero_lt_one; grind
            have h1t2In : vw3a.contains (1 + t * t) := by
              have h' := hadd1 (CReal.ofRat 1) (t * t) (CReal.inBall_point 1) (hsq t htIn) trivial
              rwa [CReal.ofRat_one] at h'
            have hdenIn : vw3c.contains (1 + cSqrt (1 + t * t)) := by
              have h' := hadd2 (CReal.ofRat 1) (cSqrt (1 + t * t)) (CReal.inBall_point 1)
                (hsqrt _ h1t2In h1t2Nn) trivial
              rwa [CReal.ofRat_one] at h'
            wp_unfold; exact hJn 1#64 mS5 ⟨st5, vw', hwf5, hExt15, Or.inr rfl,
              fun _ => hdiv t (1 + cSqrt (1 + t * t)) htIn hdenIn hdenNe,
              by simp only [↓reduceIte]; framecalc using h⟩
          · intro h0 hmS5; subst h0; dsimp only
            fbranch h0' hne; rotate_left; · exact absurd rfl hne
            have h := binLeft hw03
              (by framecalc using hmS5 : (ArbBinRest st5 w w (w + 120#64) vw vw3c ⋆ _) mS5)
            have h := monoRest hExt5 (by framecalc using h : (ArbUnaryRest st4 res x _ ⋆ _) mS5)
            have h := toMagSlot (by framecalc using h : (MagAt scrPtr _ ⋆ _) mS5)
            have h := toArbSlot (by framecalc using h : (ArbAt st2 (w + 40#64) _ ⋆ _) mS5)
            have h := toArbSlot (by framecalc using h : (ArbAt st4 (w + 80#64) _ ⋆ _) mS5)
            have h := toArbSlot (by framecalc using h : (ArbAt st5 (w + 120#64) _ ⋆ _) mS5)
            exact hFail st5 mS5 hwf5 hExt15 (by framecalc using h)
        · intro h0 hmS4; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
          have h := binRight hw32
            (by framecalc using hmS4 : (ArbBinRest st4 (w + 120#64) (w + 80#64) _ _ _ ⋆ _) mS4)
          have h := monoRest hExt4 (by framecalc using h : (ArbUnaryRest st3 res x _ ⋆ _) mS4)
          have h := toMagSlot (by framecalc using h : (MagAt scrPtr _ ⋆ _) mS4)
          have h := toArbSlot (by framecalc using h : (ArbAt st3 w _ ⋆ _) mS4)
          have h := toArbSlot (by framecalc using h : (ArbAt st2 (w + 40#64) _ ⋆ _) mS4)
          have h := toArbSlot (by framecalc using h : (ArbAt st4 (w + 80#64) _ ⋆ _) mS4)
          exact hFail st4 mS4 hwf4 hExt14 (by framecalc using h)
      · intro h0 hmS3; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
        have h := restEq (by framecalc using hmS3 : (ArbUnaryRest st3 (w + 120#64) _ vw3a ⋆ _) mS3)
        have h := monoRest hExt3 (by framecalc using h : (ArbUnaryRest st2 res x _ ⋆ _) mS3)
        have h := toMagSlot (by framecalc using h : (MagAt scrPtr _ ⋆ _) mS3)
        have h := toArbSlot (by framecalc using h : (ArbAt st2 w _ ⋆ _) mS3)
        have h := toArbSlot (by framecalc using h : (ArbAt st2 (w + 40#64) _ ⋆ _) mS3)
        have h := toArbSlot (by framecalc using h : (ArbAt st2 (w + 80#64) _ ⋆ _) mS3)
        exact hFail st3 mS3 hwf3 hExt13 (by framecalc using h)
    · intro h0 hmS2; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
      have h := binDisj hw32 hw31 hw21 (by framecalc using hmS2 :
        (ArbBinRest st2 (w + 120#64) (w + 80#64) (w + 40#64) _ _ ⋆ _) mS2)
      have h := monoRest hExt2 (by framecalc using h : (ArbUnaryRest st1 res x _ ⋆ _) mS2)
      have h := toMagSlot (by framecalc using h : (MagAt scrPtr _ ⋆ _) mS2)
      have h := toArbSlot (by framecalc using h : (ArbAt st1 w _ ⋆ _) mS2)
      have h := toArbSlot (by framecalc using h : (ArbAt st2 (w + 40#64) _ ⋆ _) mS2)
      have h := toArbSlot (by framecalc using h : (ArbAt st2 (w + 80#64) _ ⋆ _) mS2)
      exact hFail st2 mS2 hwf2 hExt12 (by framecalc using h)
  · intro h0 hmS1; subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
    have h := restDisj hw10 (by framecalc using hmS1 : (ArbUnaryRest st1 (w + 40#64) w vw ⋆ _) mS1)
    have h := monoRest hExt1 (by framecalc using h : (ArbUnaryRest stL res x _ ⋆ _) mS1)
    have h := toMagSlot (by framecalc using h : (MagAt scrPtr _ ⋆ _) mS1)
    have h := toArbSlot (by framecalc using h : (ArbAt st1 w _ ⋆ _) mS1)
    have h := toArbSlot (by framecalc using h : (ArbAt stL (w + 80#64) _ ⋆ _) mS1)
    exact hFail st1 mS1 hwf1 hExt1 (by framecalc using h)

private theorem atan_finalize_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {st stC : PoolState} {ctx poolPtr scrPtr res x prec halv ok1 : BitVec 64}
    {scrCap : Nat} {bx : RatBall} {vs : ArbVal} {R : Mem 64 → Prop} {mC : Mem 64}
    (hMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec)
    (hMagAdd : Γ.Has "mag_add" magAddSpec) (hSetRnd : Γ.Has "arb_set_round" arbSetRoundFullSpec)
    (hcap58 : scrCap < 2 ^ 58) (hscrPos : 0 < scrPtr.toNat)
    (hscrFit : scrPtr.toNat + scrCap < 2 ^ 64) (h192Le : 32 + 160 ≤ scrCap)
    (hwfC : stC.Wf) (hExtAllC : st.Extends stC) (hok101 : ok1 = 0#64 ∨ ok1 = 1#64)
    (hhLe : halv.toNat ≤ 8)
    (hvsIn : ok1 = 1#64 → vs.contains (cAtan (atanHalveIter (CReal.ofRat bx.mid) halv.toNat)))
    (hmC : ((if ok1 = 1#64 then
        ArbAt stC (scrPtr + 32#64 + 120#64) vs ⋆ ArbSlot (scrPtr + 32#64) ⋆
        ArbSlot (scrPtr + 32#64 + 40#64) ⋆ ArbSlot (scrPtr + 32#64 + 80#64) ⋆
        MagAt scrPtr (some bx.rad) ⋆ MagSlot (scrPtr + 16#64)
      else region scrPtr 32 ⋆ region (scrPtr + 32#64) 160) ⋆
      ArbCtxPtrs ctx poolPtr stC (scrPtr + 192#64) (scrCap - 192) ⋆
      ArbSlot res ⋆ ArbUnaryRest stC res x (.ball bx) ⋆ R) mC)
    {eThen : Tup Cont [[i64]] → Expr Val Cont [i64]}
    {k1 k2 : Tup Cont [[i64]] → Tup Val [] → Expr Val Cont [i64]}
    (heThen : ∀ (Js : Tup Cont [[i64]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "arb_mul_2exp_si"
        (Arg.var (scrPtr + 32#64 + 120#64), Arg.var (scrPtr + 32#64 + 120#64),
          Arg.var halv, ()) (k1 Js)) m' → wp Γ Q X (eThen Js) m')
    (hk1 : ∀ (Js : Tup Cont [[i64]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := []) "mag_add"
        (Arg.var (scrPtr + 32#64 + 120#64 + 24#64), Arg.var (scrPtr + 32#64 + 120#64 + 24#64),
          Arg.var scrPtr, ()) (k2 Js)) m' → wp Γ Q X (k1 Js ()) m')
    (hk2 : ∀ (Js : Tup Cont [[i64]]) m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "arb_set_round"
        (Arg.var ctx, Arg.var res, Arg.var (scrPtr + 32#64 + 120#64), Arg.var prec, ()) fun r =>
        .jump Js.1 (Arg.var r.1, ())) m' → wp Γ Q X (k2 Js ()) m')
    (hQ : AtanPost Q ctx poolPtr scrPtr res x st scrCap bx R) :
    wp Γ Q X (.group (sig := [[i64]]) (fun _ => .cons (fun r =>
        Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 8#64)) fun a8 =>
        Expr.store (t := i64) (Arg.var scrPtr) (Arg.var a8.1)
          (Expr.let_ (op2 (OpCode.add i64) (Arg.var ctx) (Arg.imm 16#64)) fun a16 =>
          Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 scrCap)) (Arg.var a16.1)
            (.ret (Arg.var r.1, ())))) .nil)
      (fun Js => Expr.let_ (op2 (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
          (Arg.var ok1) (Arg.imm 0#64)) fun c =>
        Expr.jnz (Arg.var c.1) (eThen Js) (.jump Js.1 (Arg.var ok1, ())))) mC := by
  refine wp_join_vars1 (fun okF mF => ∃ (stF : PoolState) (vres : ArbVal),
      stF.Wf ∧ stC.Extends stF ∧ (okF = 0#64 ∨ okF = 1#64) ∧
      (okF = 1#64 → ∀ r, CReal.inBall r bx → vres.contains (cAtan r)) ∧
      ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 192#64) (scrCap - 192) ⋆
        region scrPtr 32 ⋆ region (scrPtr + 32#64) 160 ⋆
        ArbUnaryRest stF res x (.ball bx) ⋆ R) mF)
    (fun _ okF mF ⟨stF, vres, hwfF, hExtF, hokF01, hinc, hmF⟩ => by
      dsimp only [Blocks.get_here]
      obtain ⟨hok1, hok2, hctxF⟩ := arb_ctx_restore_two (sz1 := 32) (sz2 := 160)
        hcap58 hscrPos hscrFit h192Le (by framecalc using hmF :
          (ArbCtxPtrs ctx poolPtr stF (scrPtr + 192#64) (scrCap - 192) ⋆
            region scrPtr 32 ⋆ region (scrPtr + 32#64) 160 ⋆ _) mF)
      have hExtAll := PoolState.Extends.trans hExtAllC hExtF
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      rcases hokF01 with rfl | rfl
      · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hctxF
        exact (hQ 0#64 stF .indet _ (Or.inl rfl) hwfF hExtAll).2 rfl (by framecalc using hctxF)
      · simp only [↓reduceIte] at hctxF
        exact (hQ 1#64 stF vres _ (Or.inr rfl) hwfF hExtAll).1 rfl
          (fun r hr _ => hinc rfl r hr) (fun _ _ _ _ => trivial) (by framecalc using hctxF)) ?_
  intro Js hJf; fbranch hokNz hok0; rotate_left
  · change ok1 = 0#64 at hok0; subst hok0
    simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmC
    wp_unfold; exact hJf 0#64 mC ⟨stC, .indet, hwfC, PoolState.Extends.refl stC, Or.inl rfl,
      fun h => absurd h (by decide),
      by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; framecalc using hmC⟩
  have hok1Eq : ok1 = 1#64 := hok101.resolve_left hokNz; subst hok1Eq; simp only [↓reduceIte] at hmC
  refine heThen (Js, ()) mC ?_
  have hmU3 := arbUnaryPre_of_eq
    (by framecalc using hmC : (ArbAt stC (scrPtr + 32#64 + 120#64) vs ⋆ _) mC)
  refine wp_call_spec hMul2 ?_; dsimp only [vals, Arg.val]
  refine ⟨stC, vs, _, hwfC, hmU3, fun vs2 mD hsc _ _ hmD => ?_⟩; dsimp only
  have hmDu := restEq (by framecalc using hmD :
    (ArbUnaryRest stC (scrPtr + 32#64 + 120#64) (scrPtr + 32#64 + 120#64) vs ⋆ _) mD)
  have hhalvI : halv.toInt = (halv.toNat : Int) := bv64_toInt_eq_toNat_of_lt (by omega)
  have hvs2In : vs2.contains (cAtan (CReal.ofRat bx.mid)) := by
    have h := hsc _ (hvsIn rfl); rwa [hhalvI, ← cAtan_halve_iter] at h
  refine hk1 (Js, ()) mD ?_
  refine wp_arb_widen_rad hMagAdd (MagReads.of_magAt (by framecalc using hmDu))
    (by framecalc using hmDu) fun vsW mE hadd hnone hind hmE => ?_
  have hvsAll : ∀ r : CReal, CReal.inBall r bx → vsW.contains (cAtan r) := fun r hr => by
    have hlip := cAtan_lipschitz_staged bx.rad_nonneg (x := r) (y := CReal.ofRat bx.mid)
      (by obtain ⟨h1, h2⟩ := hr; grind)
    have h := arb_widen_ball_rad hvs2In hadd hnone hind
      (δ := cAtan r - cAtan (CReal.ofRat bx.mid)) (fun e he => by cases he; exact hlip)
    rwa [arbTrans_creal_add_sub] at h
  have hresNeS : res ≠ scrPtr + 32#64 + 120#64 := arbSlot_ne_arbAt_t
    (by framecalc using hmE : (ArbSlot res ⋆ ArbAt stC (scrPtr + 32#64 + 120#64) vsW ⋆ _) mE)
  have hmUR := arbUnaryPre_of_disj hresNeS
    (by framecalc using hmE : (ArbSlot res ⋆ ArbAt stC (scrPtr + 32#64 + 120#64) vsW ⋆ _) mE)
  refine hk2 (Js, ()) mE ?_; refine wp_call_spec hSetRnd ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 192#64, stC, scrCap - 192, vsW, _, hwfC, by framecalc using hmUR,
    fun okF stF vres mF _ hwfF hExtF => ?_⟩
  have hDone : ∀ (okV : BitVec 64) (v' : ArbVal) (mF : Mem 64), (okV = 0#64 ∨ okV = 1#64) →
      (okV = 1#64 → ∀ r, CReal.inBall r bx → v'.contains (cAtan r)) →
      (ArbCtxPtrs ctx poolPtr stF (scrPtr + 192#64) (scrCap - 192) ⋆
        (if okV = 1#64 then ArbAt stF res v' else ArbSlot res) ⋆
        ArbUnaryRest stF res (scrPtr + 32#64 + 120#64) vsW ⋆
        MagAt scrPtr (some bx.rad) ⋆ MagSlot (scrPtr + 16#64) ⋆
        ArbSlot (scrPtr + 32#64) ⋆ ArbSlot (scrPtr + 32#64 + 40#64) ⋆
        ArbSlot (scrPtr + 32#64 + 80#64) ⋆ ArbUnaryRest stC res x (.ball bx) ⋆ R) mF →
      wp Γ Q X (.jump (Js, ()).1 (Arg.var okV, ())) mF := fun okV v' mF h01 hinc hmF => by
    have h1 := restDisj hresNeS
      (by framecalc using hmF : (ArbUnaryRest stF res (scrPtr + 32#64 + 120#64) vsW ⋆ _) mF)
    have h1 := monoRest hExtF (by framecalc using h1 : (ArbUnaryRest stC res x _ ⋆ _) mF)
    have h1 := toMagSlot (by framecalc using h1 : (MagAt scrPtr _ ⋆ _) mF)
    have h1 := toArbSlot (by framecalc using h1 : (ArbAt stF (scrPtr + 32#64 + 120#64) _ ⋆ _) mF)
    wp_unfold; exact hJf okV mF ⟨stF, v', hwfF, hExtF, h01, hinc, by
      have hc := atanSlots_to_region scrPtr (scrPtr + 32#64) mF (by framecalc using h1)
      framecalc using hc⟩
  exact ⟨fun h1 hrnd _ hmF => by
      subst h1; dsimp only; exact hDone 1#64 vres mF (Or.inr rfl)
        (fun _ r hr => hrnd _ (hvsAll r hr)) (by simp only [↓reduceIte]; framecalc using hmF),
    fun h0 hmF => by
      subst h0; dsimp only; exact hDone 0#64 .indet mF (Or.inl rfl)
        (fun h => absurd h (by decide))
        (by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; framecalc using hmF)⟩

theorem arb_atan_wp (Γ : Env)
    (hFin : Γ.Has "arb_is_finite" arbIsFiniteFullSpec)
    (hIndet : Γ.Has "arb_indeterminate" arbIndeterminateSpec)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec) (hMagSet : Γ.Has "mag_set" magSetSpec)
    (hArfZeroCheck : Γ.Has "arf_is_zero" arfIsZeroReadsSpec)
    (hArfZero : Γ.Has "arf_zero" arfZeroSpec) (hArfSet : Γ.Has "arf_set" arfSetAliasSpec)
    (hMagZero : Γ.Has "mag_zero" magZeroSpec) (hOne : Γ.Has "arb_one" arbOneSpec)
    (hGetMag : Γ.Has "arf_get_mag" arfGetMagReadsSpec) (hMagAdd : Γ.Has "mag_add" magAddSpec)
    (hSqr : Γ.Has "arb_sqr" arbSqrFullSpec) (hAdd : Γ.Has "arb_add" arbAddFullSpec)
    (hSqrt : Γ.Has "arb_sqrt" arbSqrtFullSpec) (hDiv : Γ.Has "arb_div" arbDivFullSpec)
    (hAtanSmall : Γ.Has "arb_atan_small" arbAtanSmallFullSpec)
    (hMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec)
    (hSetRnd : Γ.Has "arb_set_round" arbSetRoundFullSpec) :
    ∀ xs m Q X, arbAtanFullSpec xs m Q X → Func.wp Γ arb_atan.body xs m Q X := by
  rintro ⟨ctx, res, x, prec, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, vx, R, hwf, hprec, hm, hQ⟩
  have hprec : prec.toNat ≤ 2 ^ 27 := hprec _ rfl
  dsimp only [Func.wp, arb_atan, arb_atan_body]
  obtain ⟨hrx, hmSlot0⟩ :=
    arbUnaryPre_extract (by framecalc using hm : (ArbUnaryPre st res x vx ⋆ _) m)
  refine wp_call_spec hFin ?_; dsimp only [vals, Arg.val]; refine ⟨st, vx, hwf, hrx, ?_⟩; dsimp only
  fbranch hnf hf
  · refine wp_call_spec hIndet ?_; dsimp only [vals, Arg.val]
    refine ⟨st, ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ ArbUnaryRest st res x vx ⋆ R,
      hwf, by framecalc using hmSlot0, fun m1 hm1 => by
        dsimp only; wp_unfold
        exact (hQ 1#64 st .indet m1 (Or.inr rfl) hwf (PoolState.Extends.refl st)).1
          rfl (fun _ _ _ => trivial) (fun h => by cases h) (by framecalc using hm1)⟩
  obtain ⟨bx, rfl⟩ : ∃ bx, vx = .ball bx := by
    cases vx with | ball b => exact ⟨b, rfl⟩ | indet => simp [ArbVal.isFinite] at hf
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine wp_arb_alloc_two_or_fail hAlloc (sz1 := 32) (sz2 := 160) (n2 := 4#64)
    ?_ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by framecalc using hm) ?_ ?_
  · rfl
  · intro mF hmF
    have hmS := (arbUnaryPre_extract (by framecalc using hmF : (ArbUnaryPre st res x _ ⋆ _) mF)).2
    wp_unfold; exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf
      (PoolState.Extends.refl st)).2 rfl (by framecalc using hmS)
  intro m2 _ _ _ h192Le hp1Nz hp2Nz hm2; let mw := scrPtr; let w := scrPtr + 32#64
  have hm2M := arbTrans_region_to_magSlots_sep 2 (by decide)
    (by framecalc using hm2 : (region mw 32 ⋆ _) m2)
  have hm2A := arbTrans_region_to_arbSlots_sep 4 (by decide)
    (by framecalc using hm2M : (region w 160 ⋆ _) m2)
  simp only [arbTrans_magSlots, arbTrans_arbSlots, BitVec.add_assoc] at hm2A
  obtain ⟨⟨_, _, ⟨rfl, rfl⟩, _, hrmx2⟩, _⟩ :=
    arbUnaryPre_extract (by framecalc using hm2A : (ArbUnaryPre st res x _ ⋆ _) m2)
  obtain ⟨xmR, xeR, hwfR, hvalR, hldr0, hldr1⟩ := MagReads.load_pair hrmx2
  wp_unfold; refine wp_call_spec hMagSet ?_; dsimp only [vals, Arg.val]
  refine ⟨xmR, xeR, _, hldr0, hldr1, hwfR, by framecalc using hm2A, fun m3 hm3 => ?_⟩
  dsimp only; rw [hvalR] at hm3
  obtain ⟨⟨_, _, ⟨rfl, rfl⟩, hrfx3, _⟩, _⟩ :=
    arbUnaryPre_extract (by framecalc using hm3 : (ArbUnaryPre st res x _ ⋆ _) m3)
  refine wp_call_spec hArfZeroCheck ?_; dsimp only [vals, Arg.val]
  refine ⟨st, .finite bx.mid, hwf, hrfx3, ?_⟩; dsimp only; fbranch hmid0 hmidNz
  · have hbm0 : bx.mid = 0 := by
      by_cases h : bx.mid = 0
      · exact h
      · simp only [ArfVal.finite.injEq, h, ↓reduceIte] at hmid0; exact absurd rfl hmid0
    exact atan_zero_mid_wp (sz1 := 32) (sz2 := 160) (xradPtr := mw) (m4 := m3)
      (Extra := MagSlot (mw + 16#64) ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆
        ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64))
      hArfZero hMagSet hcap58 hscrPos hscrFit h192Le hwf hbm0 (by framecalc using hm3)
      (fun {P} {m'} hm' => atanSlots_to_region mw w m' (by framecalc using hm'))
      (fun _ h => by wp_unfold; exact h) hQ
  wp_unfold; refine wp_arb_copy_mid_to_fresh hArfSet hMagZero hwf
    (by framecalc using hm3) fun m4 hm4 => ?_
  wp_unfold; refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, by framecalc using hm4, fun m5 hm5 => ?_⟩; dsimp only
  have hwpLe : (prec + 24#64).toNat ≤ 2 ^ 28 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  refine wp_join_vars2 (fun halv okB mB => ∃ (stB : PoolState) (vw : ArbVal),
      stB.Wf ∧ st.Extends stB ∧ (okB = 0#64 ∨ okB = 1#64) ∧ halv.toNat ≤ 8 ∧
      (okB = 1#64 → vw.contains (atanHalveIter (CReal.ofRat bx.mid) halv.toNat)) ∧
      ((if okB = 1#64 then
          ArbAt stB w vw ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ ArbSlot (w + 120#64) ⋆
          MagAt mw (some bx.rad) ⋆ MagSlot (mw + 16#64)
        else region mw 32 ⋆ region w 160) ⋆
        ArbCtxPtrs ctx poolPtr stB (scrPtr + 192#64) (scrCap - 192) ⋆
        ArbSlot res ⋆ ArbUnaryRest stB res x (.ball bx) ⋆ R) mB) ?_ ?_; rotate_left
  · intro Jbrk hJbrk
    let LoopInv : Nat → Tup Val [i64, i64] → Mem 64 → Prop := fun meas vs ml =>
      let halv := vs.1; let ok := vs.2.1
      ∃ (stL : PoolState) (vw : ArbVal),
        stL.Wf ∧ st.Extends stL ∧ (ok = 0#64 ∨ ok = 1#64) ∧ halv.toNat ≤ 8 ∧
        meas = 8 - halv.toNat ∧
        (ok = 1#64 → vw.contains (atanHalveIter (CReal.ofRat bx.mid) halv.toNat)) ∧
        ((if ok = 1#64 then
            ArbAt stL w vw ⋆ ArbSlot (w + 40#64) ⋆
            ArbAt stL (w + 80#64) (.ball (RatBall.point 1)) ⋆ ArbSlot (w + 120#64) ⋆
            MagAt mw (some bx.rad) ⋆ MagSlot (mw + 16#64)
          else region mw 32 ⋆ region w 160) ⋆
          ArbCtxPtrs ctx poolPtr stL (scrPtr + 192#64) (scrCap - 192) ⋆
          ArbSlot res ⋆ ArbUnaryRest stL res x (.ball bx) ⋆ R) ml
    refine wp_loop_group LoopInv ?_ ?_
    · rintro L _ ⟨halv, ok, ⟨⟩⟩ ml hBack ⟨stL, vw, hwfL, hExtL, hok01, hhLe, rfl, hvwIn, hml⟩
      dsimp only [Blocks.get_here]
      have hExitOk : ∀ (m' : Mem 64), (ok = 1#64) →
          (ArbAt stL w vw ⋆ ArbSlot (w + 40#64) ⋆
            ArbAt stL (w + 80#64) (.ball (RatBall.point 1)) ⋆ ArbSlot (w + 120#64) ⋆
            MagAt mw (some bx.rad) ⋆ MagSlot (mw + 16#64) ⋆
            ArbCtxPtrs ctx poolPtr stL (scrPtr + 192#64) (scrCap - 192) ⋆
            ArbSlot res ⋆ ArbUnaryRest stL res x (.ball bx) ⋆ R) m' →
          Jbrk (halv, 1#64, ()) m' := fun m' h1 hm' => by
        have hs := arbTrans_arbAt_to_slot_sep
          (by framecalc using hm' : (ArbAt stL (w + 80#64) _ ⋆ _) m')
        exact hJbrk halv 1#64 m' ⟨stL, vw, hwfL, hExtL, Or.inr rfl, hhLe, fun _ => hvwIn h1,
          by simp only [↓reduceIte]; framecalc using hs⟩
      fbranch hhLt hhGe; rotate_left
      · rcases hok01 with rfl | rfl
        · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hml
          wp_unfold; exact hJbrk halv 0#64 ml ⟨stL, .indet, hwfL, hExtL, Or.inl rfl, hhLe,
            fun h => absurd h (by decide),
            by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hml⟩
        · simp only [↓reduceIte] at hml; wp_unfold; exact hExitOk ml rfl (by framecalc using hml)
      fbranch hokNz hok0; rotate_left
      · change ok = 0#64 at hok0; subst hok0
        simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hml
        wp_unfold; exact hJbrk halv 0#64 ml ⟨stL, .indet, hwfL, hExtL, Or.inl rfl, hhLe,
          fun h => absurd h (by decide),
          by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hml⟩
      have hok1 : ok = 1#64 := hok01.resolve_left hokNz
      subst hok1; simp only [↓reduceIte] at hml
      obtain ⟨hcap2, hpos2, hfit2, hmlU⟩ := arbCtxPtrs_unpack (by framecalc using hml :
        (ArbCtxPtrs ctx poolPtr stL (scrPtr + 192#64) (scrCap - 192) ⋆ _) ml)
      obtain ⟨mvW, rvW, _, hrfW, hrmW⟩ :=
        ArbReads.of_arbAt (by framecalc using hmlU : (ArbAt stL w vw ⋆ _) ml)
      wp_unfold; refine ⟨poolPtr, loadVal_cell64 (by framecalc using hmlU), ?_⟩
      refine wp_call_spec hGetMag ?_; dsimp only [vals, Arg.val]
      refine ⟨stL, mvW, _, hwfL, hrfW, by framecalc using hmlU, fun vm mL1 _ _ hmL1 => ?_⟩
      dsimp only
      obtain ⟨_, _, _, _, hrmW1⟩ :=
        ArbReads.of_arbAt (by framecalc using hmL1 : (ArbAt stL w vw ⋆ _) mL1)
      wp_unfold; refine wp_mag_add_reads hMagAdd (MagReads.of_magAt (by framecalc using hmL1)) hrmW1
        (arbTrans_magAt_to_slot_sep (by framecalc using hmL1 : (MagAt (mw + 16#64) vm ⋆ _) mL1))
        fun vam mL2 _ hmL2 => ?_
      have hmL2C := arbCtxPtrs_pack hcap2 hpos2 hfit2 (by framecalc using hmL2 :
        (cell64 ctx poolPtr ⋆ cell64 (ctx + 8#64) (scrPtr + 192#64) ⋆
          cell64 (ctx + 16#64) (BitVec.ofNat 64 (scrCap - 192)) ⋆
          BiPool.At poolPtr stL ⋆ region (scrPtr + 192#64) (scrCap - 192) ⋆ _) mL2)
      obtain ⟨amM, amE, _, _, hldM0, hldM1⟩ := MagReads.load_pair
        (MagReads.of_magAt (by framecalc using hmL2C : (MagAt (mw + 16#64) vam ⋆ _) mL2))
      have hmL2s := arbTrans_magAt_to_slot_sep
        (by framecalc using hmL2C : (MagAt (mw + 16#64) _ ⋆ _) mL2)
      wp_unfold; refine ⟨amM, hldM0, ?_⟩; fbranch hm1 hm2
      · exact hExitOk mL2 rfl (by framecalc using hmL2s)
      refine ⟨amE, hldM1, ?_⟩; fbranch he1 he2
      · exact hExitOk mL2 rfl (by framecalc using hmL2s)
      refine wp_join0_same True ?_ ?_; rotate_left
      · intro _ hJgo
        wp_unfold; refine ⟨amE, hldM1, ?_⟩; fbranch he3 he4; rotate_left; · exact hJgo trivial
        refine ⟨amM, hldM0, ?_⟩; fbranch hm3 hm4
        · exact hExitOk mL2 rfl (by framecalc using hmL2s)
        · exact hJgo trivial
      intro _ _; dsimp only [Blocks.get_here]
      let t := atanHalveIter (CReal.ofRat bx.mid) halv.toNat
      have htIn : vw.contains t := hvwIn rfl
      have hh8 : halv.toNat < 8 := by
        have h8 : (8 : BitVec 64).toNat = 8 := rfl
        rw [h8] at hhLt; exact hhLt
      have hhalv1 : (halv + 1#64).toNat = halv.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      refine wp_join_vars1 (fun okN mN => ∃ (stN : PoolState) (vw' : ArbVal),
          stN.Wf ∧ stL.Extends stN ∧ (okN = 0#64 ∨ okN = 1#64) ∧
          (okN = 1#64 → vw'.contains (atanHalveRef t)) ∧
          ((if okN = 1#64 then
              ArbAt stN w vw' ⋆ ArbSlot (w + 40#64) ⋆
              ArbAt stN (w + 80#64) (.ball (RatBall.point 1)) ⋆ ArbSlot (w + 120#64) ⋆
              MagAt mw (some bx.rad) ⋆ MagSlot (mw + 16#64)
            else region mw 32 ⋆ region w 160) ⋆
            ArbCtxPtrs ctx poolPtr stN (scrPtr + 192#64) (scrCap - 192) ⋆
            ArbSlot res ⋆ ArbUnaryRest stN res x (.ball bx) ⋆ R) mN)
        (fun _ okN mN ⟨stN, vw', hwfN, hExtN, hokN01, hvw'In, hmN⟩ => by
          dsimp only [Blocks.get_here]; wp_unfold
          exact hBack (8 - (halv + 1#64).toNat) (halv + 1#64, okN, ()) mN
            (by dsimp only; rw [hhalv1]; omega)
            ⟨stN, vw', hwfN, PoolState.Extends.trans hExtL hExtN, hokN01,
              by dsimp only; rw [hhalv1]; omega, rfl,
              fun h1 => by dsimp only; rw [hhalv1]; exact hvw'In h1, hmN⟩) ?_
      intro _ hJn
      exact atan_halve_step_wp (w := w) hSqr hAdd hSqrt hDiv hwfL htIn
        (by framecalc using hmL2s) (fun _ h => by wp_unfold; exact h)
        (fun _ h => by wp_unfold; exact h) (fun _ h => by wp_unfold; exact h)
        (fun _ h => by wp_unfold; exact h) (fun _ h => by wp_unfold; exact h) hJn
    · intro L hL; wp_unfold
      exact hL 8 (0#64, 1#64, ()) m5 ⟨st, .ball (RatBall.point bx.mid), hwf,
        PoolState.Extends.refl st, Or.inr rfl, by decide, by decide,
        fun _ => by
          rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; exact CReal.inBall_point bx.mid,
        by simp only [↓reduceIte]; framecalc using hm5⟩
  intro _ halv okB mB ⟨stB, vw, hwfB, hExtB, hokB01, hhLe, hvwIn, hmB⟩
  dsimp only [Blocks.get_here]
  refine wp_join_vars1 (fun ok1 mC => ∃ (stC : PoolState) (vs : ArbVal),
      stC.Wf ∧ stB.Extends stC ∧ (ok1 = 0#64 ∨ ok1 = 1#64) ∧
      (ok1 = 1#64 → vs.contains (cAtan (atanHalveIter (CReal.ofRat bx.mid) halv.toNat))) ∧
      ((if ok1 = 1#64 then
          ArbAt stC (w + 120#64) vs ⋆ ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆
          MagAt mw (some bx.rad) ⋆ MagSlot (mw + 16#64)
        else region mw 32 ⋆ region w 160) ⋆
        ArbCtxPtrs ctx poolPtr stC (scrPtr + 192#64) (scrCap - 192) ⋆
        ArbSlot res ⋆ ArbUnaryRest stC res x (.ball bx) ⋆ R) mC) ?_ ?_; rotate_left
  · intro _ hJc
    fbranch hokNz hok0; rotate_left
    · change okB = 0#64 at hok0; subst hok0
      simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmB
      wp_unfold; exact hJc 0#64 mB ⟨stB, .indet, hwfB, PoolState.Extends.refl stB, Or.inl rfl,
        fun h => absurd h (by decide),
        by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hmB⟩
    have hok1 : okB = 1#64 := hokB01.resolve_left hokNz
    subst hok1; simp only [↓reduceIte] at hmB
    have hw30 : w + 120#64 ≠ w := arbSlot_ne_arbAt_t
      (by framecalc using hmB : (ArbSlot (w + 120#64) ⋆ ArbAt stB w vw ⋆ _) mB)
    have hmU := arbUnaryPre_of_disj hw30
      (by framecalc using hmB : (ArbSlot (w + 120#64) ⋆ ArbAt stB w vw ⋆ _) mB)
    wp_unfold; refine wp_call_spec hAtanSmall ?_; dsimp only [vals, Arg.val]
    refine ⟨poolPtr, scrPtr + 192#64, stB, scrCap - 192, vw, _, hwfB,
      fun _ h => by cases h; exact hwpLe,
      by framecalc using hmU, fun ok1 stC vs mC _ hwfC hExtC => ?_⟩
    constructor
    · intro h1 hatan _ hmC; subst h1; dsimp only
      have h := restDisj hw30 (by framecalc using hmC : (ArbUnaryRest stC (w + 120#64) w vw ⋆ _) mC)
      have h := monoRest hExtC (by framecalc using h : (ArbUnaryRest stB res x _ ⋆ _) mC)
      have h := toArbSlot (by framecalc using h : (ArbAt stC w _ ⋆ _) mC)
      wp_unfold; exact hJc 1#64 mC ⟨stC, vs, hwfC, hExtC, Or.inr rfl,
        fun _ => hatan _ (hvwIn rfl) trivial, by simp only [↓reduceIte]; framecalc using h⟩
    · intro h0 hmC; subst h0; dsimp only
      have h := restDisj hw30 (by framecalc using hmC : (ArbUnaryRest stC (w + 120#64) w vw ⋆ _) mC)
      have h := monoRest hExtC (by framecalc using h : (ArbUnaryRest stB res x _ ⋆ _) mC)
      have h := toMagSlot (by framecalc using h : (MagAt mw _ ⋆ _) mC)
      have h := toArbSlot (by framecalc using h : (ArbAt stC w _ ⋆ _) mC)
      wp_unfold; exact hJc 0#64 mC ⟨stC, .indet, hwfC, hExtC, Or.inl rfl,
        fun h => absurd h (by decide),
        by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
           have hc := atanSlots_to_region mw w mC (by framecalc using h)
           framecalc using hc⟩
  intro _ ok1 mC ⟨stC, vs, hwfC, hExtC, hok101, hvsIn, hmC⟩
  dsimp only [Blocks.get_here]
  have hExtAllC := PoolState.Extends.trans hExtB hExtC
  exact atan_finalize_wp hMul2 hMagAdd hSetRnd
    hcap58 hscrPos hscrFit h192Le hwfC hExtAllC hok101 hhLe hvsIn hmC
    (fun _ _ h => by wp_unfold; exact h) (fun _ _ h => by wp_unfold; exact h)
    (fun _ _ h => by wp_unfold; exact h) hQ

private theorem pi_machin_term_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {st : PoolState} {ctx poolPtr scrPtr dst d wp_ : BitVec 64} {scrCap : Nat}
    {Rest : PoolState → Mem 64 → Prop} {m : Mem 64}
    (hDivSi : Γ.Has "arb_div_si" arbDivSiFullSpec)
    (hAtanSmall : Γ.Has "arb_atan_small" arbAtanSmallFullSpec)
    (hwf : st.Wf) (hdNe : d.toInt ≠ 0) (hwpLe : wp_.toNat ≤ 2 ^ 28)
    (hRestMono : ∀ {st1 st2 m'}, st1.Extends st2 → Rest st1 m' → Rest st2 m')
    (hm : (ArbCtxPtrs ctx poolPtr st (scrPtr + 120#64) (scrCap - 120) ⋆
      ArbAt st scrPtr (.ball (RatBall.point 1)) ⋆ ArbSlot dst ⋆ Rest st) m)
    {J : Cont [i64]} {eTerm : Expr Val Cont rs} {eAtan : Expr Val Cont rs}
    (heTerm : ∀ m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "arb_div_si"
        (Arg.var ctx, Arg.var scrPtr, Arg.var scrPtr, Arg.var d, Arg.var wp_, ()) fun r1 =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
          (Arg.var r1.1) (Arg.imm 0#64)) fun c1 =>
        Expr.jnz (Arg.var c1.1) (.jump J (Arg.imm 0#64, ())) eAtan) m' → wp Γ Q X eTerm m')
    (heAtan : ∀ m',
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "arb_atan_small"
        (Arg.var ctx, Arg.var dst, Arg.var scrPtr, Arg.var wp_, ()) fun r2 =>
        Expr.let_ (op2 (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
          (Arg.var r2.1) (Arg.imm 0#64)) fun c2 =>
        Expr.jnz (Arg.var c2.1) (.jump J (Arg.imm 0#64, ())) (.jump J (Arg.imm 1#64, ()))) m' →
      wp Γ Q X eAtan m')
    (hOk : ∀ st1 vt m1, st1.Wf → st.Extends st1 →
      vt.contains (cAtan (CReal.ofRat (1 / (d.toInt : Rat)))) →
      (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 120#64) (scrCap - 120) ⋆
        ArbSlot scrPtr ⋆ ArbAt st1 dst vt ⋆ Rest st1) m1 → J (1#64, ()) m1)
    (hFail : ∀ st1 m1, st1.Wf → st.Extends st1 →
      (ArbCtxPtrs ctx poolPtr st1 (scrPtr + 120#64) (scrCap - 120) ⋆
        ArbSlot scrPtr ⋆ ArbSlot dst ⋆ Rest st1) m1 → J (0#64, ()) m1) :
    wp Γ Q X eTerm m := by
  refine heTerm m ?_
  have hmU0 := arbUnaryPre_of_eq (by framecalc using hm : (ArbAt st scrPtr _ ⋆ _) m)
  refine wp_call_spec hDivSi ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 120#64, st, scrCap - 120, .ball (RatBall.point 1), _, hwf,
    by framecalc using hmU0, fun ok0 st0 va m3 _ hwf0 hExt0 => ⟨fun h1 hdiv hm3 => by
      subst h1; dsimp only; fbranch h0' hne'; · exact absurd h0' (by decide)
      have hm3u := arbTrans_arbUnaryRest_eq_sep
        (by framecalc using hm3 : (ArbUnaryRest st0 scrPtr scrPtr _ ⋆ _) m3)
      have hm3r := sep_mono (P' := Rest st0) (fun _ h => hRestMono hExt0 h)
        (by framecalc using hm3u : (Rest st ⋆ _) m3)
      have hdw : dst ≠ scrPtr := arbSlot_ne_arbAt_t
        (by framecalc using hm3r : (ArbSlot dst ⋆ ArbAt st0 scrPtr va ⋆ _) m3)
      have hmU1 := arbUnaryPre_of_disj hdw
        (by framecalc using hm3r : (ArbSlot dst ⋆ ArbAt st0 scrPtr va ⋆ _) m3)
      refine heAtan m3 ?_; refine wp_call_spec hAtanSmall ?_; dsimp only [vals, Arg.val]
      refine ⟨poolPtr, scrPtr + 120#64, st0, scrCap - 120, va, _, hwf0,
        (fun _ h => by cases h; exact hwpLe), by framecalc using hmU1,
        fun ok1 st1 vt1 m4 _ hwf1 hExt1 => ⟨fun h1' hatan _ hm4 => by
          subst h1'; dsimp only; fbranch h0'' hne''; · exact absurd h0'' (by decide)
          have h1 := restDisj hdw (by framecalc using hm4 : (ArbUnaryRest st1 dst scrPtr va ⋆ _) m4)
          have h1 := sep_mono (P' := Rest st1) (fun _ h => hRestMono hExt1 h)
            (by framecalc using h1 : (Rest st0 ⋆ _) m4)
          have h1 := toArbSlot (by framecalc using h1 : (ArbAt st1 scrPtr _ ⋆ _) m4)
          have hq : va.contains (CReal.ofRat (1 / (d.toInt : Rat))) := by
            have h := hdiv (CReal.ofRat 1) (CReal.inBall_point 1) hdNe
            rwa [← CReal.ofRat_div] at h
          wp_unfold; exact hOk st1 vt1 m4 hwf1 (PoolState.Extends.trans hExt0 hExt1)
            (hatan _ hq trivial) (by framecalc using h1),
        fun h0' hm4 => by
          subst h0'; dsimp only; fbranch h0'' hne''; rotate_left; · exact absurd rfl hne''
          have h1 := restDisj hdw (by framecalc using hm4 : (ArbUnaryRest st1 dst scrPtr va ⋆ _) m4)
          have h1 := sep_mono (P' := Rest st1) (fun _ h => hRestMono hExt1 h)
            (by framecalc using h1 : (Rest st0 ⋆ _) m4)
          have h1 := toArbSlot (by framecalc using h1 : (ArbAt st1 scrPtr _ ⋆ _) m4)
          wp_unfold; exact hFail st1 m4 hwf1 (PoolState.Extends.trans hExt0 hExt1)
            (by framecalc using h1)⟩⟩,
    fun h0 hm3 => by
      subst h0; dsimp only; fbranch h0' hne; rotate_left; · exact absurd rfl hne
      have hm3u := arbTrans_arbUnaryRest_eq_sep
        (by framecalc using hm3 : (ArbUnaryRest st0 scrPtr scrPtr _ ⋆ _) m3)
      have hm3r := sep_mono (P' := Rest st0) (fun _ h => hRestMono hExt0 h)
        (by framecalc using hm3u : (Rest st ⋆ _) m3)
      wp_unfold; exact hFail st0 m3 hwf0 hExt0 (by framecalc using hm3r)⟩⟩

theorem arb_const_pi_wp (Γ : Env)
    (hAlloc : Γ.Has "arb_ctx_alloc" arbCtxAllocSpec) (hOne : Γ.Has "arb_one" arbOneSpec)
    (hDivSi : Γ.Has "arb_div_si" arbDivSiFullSpec)
    (hAtanSmall : Γ.Has "arb_atan_small" arbAtanSmallFullSpec)
    (hMul2 : Γ.Has "arb_mul_2exp_si" arbMul2ExpSiFullSpec) (hSub : Γ.Has "arb_sub" arbSubFullSpec) :
    ∀ xs m Q X, arbConstPiFullSpec xs m Q X → Func.wp Γ arb_const_pi.body xs m Q X := by
  rintro ⟨ctx, res, prec, ⟨⟩⟩ m Q X ⟨poolPtr, scrPtr, st, scrCap, R, hwf, hprec, hm, hQ⟩
  dsimp only [Func.wp, arb_const_pi, arb_const_pi_body]
  obtain ⟨hcap58, hscrPos, hscrFit, hmU⟩ :=
    arbCtxPtrs_unpack (by framecalc using hm : (ArbCtxPtrs ctx poolPtr st scrPtr scrCap ⋆ _) m)
  wp_unfold; refine ⟨scrPtr, loadVal_cell64 (by framecalc using hmU),
    BitVec.ofNat 64 scrCap, loadVal_cell64 (by framecalc using hmU), ?_⟩
  refine arbTrans_ctx_alloc_one_wp hAlloc (sz := 120) (by decide)
    (by decide) (by decide) (by decide) (by framecalc using hm)
    (fun mF hmF => by
      fbranch h0' hne; rotate_left; · exact absurd rfl hne
      wp_unfold; exact (hQ 0#64 st .indet mF (Or.inl rfl) hwf (PoolState.Extends.refl st)).2
        rfl (by framecalc using hmF))
    fun m1 _ _ _ h120Le hscrNz hm1 => ?_
  fbranch h0 hne; · exact absurd h0 hscrNz
  let w := scrPtr
  have hm1A := arbTrans_region_to_arbSlots_sep 3 (by decide)
    (by framecalc using hm1 : (region w 120 ⋆ _) m1)
  simp only [arbTrans_arbSlots, BitVec.add_assoc] at hm1A
  have hcol3 : ∀ {P : Mem 64 → Prop} {m' : Mem 64},
      (ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ P) m' → (region w 120 ⋆ P) m' :=
    fun {P} {m'} hm' => arbTrans_arbSlots_to_region_sep 3 (by decide)
      (by simp only [arbTrans_arbSlots, BitVec.add_assoc]; framecalc using hm' :
        (arbTrans_arbSlots w 3 ⋆ P) m')
  have hwpLe : (prec + 24#64).toNat ≤ 2 ^ 28 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  wp_unfold; refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
  refine ⟨st, _, hwf, by framecalc using hm1A, fun m2 hm2 => ?_⟩; dsimp only
  refine wp_join_vars1 (fun ok1 mA => ∃ (st1 : PoolState) (vt1 : ArbVal),
      st1.Wf ∧ st.Extends st1 ∧ (ok1 = 0#64 ∨ ok1 = 1#64) ∧
      (ok1 = 1#64 → vt1.contains (cAtan (CReal.ofRat (1 / 5)))) ∧
      ((if ok1 = 1#64 then ArbSlot w ⋆ ArbAt st1 (w + 40#64) vt1 ⋆ ArbSlot (w + 80#64)
        else region w 120) ⋆
        ArbCtxPtrs ctx poolPtr st1 (scrPtr + 120#64) (scrCap - 120) ⋆ ArbSlot res ⋆ R) mA)
    ?_ ?_; rotate_left
  · intro _ hJ1
    have hd5 : (BitVec.signExtend 64 (5 : BitVec 32)).toInt = 5 := by decide
    refine pi_machin_term_wp (dst := w + 40#64) (d := BitVec.signExtend 64 (5 : BitVec 32))
      (wp_ := prec + 24#64) (Rest := fun _ => ArbSlot (w + 80#64) ⋆ ArbSlot res ⋆ R)
      hDivSi hAtanSmall hwf (by omega) hwpLe (fun _ h => h) (by framecalc using hm2)
      (fun _ h => by wp_unfold; exact h)
      (fun _ h => by
        wp_unfold; rw [show BitVec.signExtend 64 (1 : BitVec 32) * 40 = 40#64 by decide]
        exact h)
      (fun st1 vt1 m4 hwf1 hExt1 hvt1 hm4 => hJ1 1#64 m4 ⟨st1, vt1, hwf1, hExt1, Or.inr rfl,
        fun _ => by rw [hd5] at hvt1; exact hvt1, by simp only [↓reduceIte]; framecalc using hm4⟩)
      (fun st1 m4 hwf1 hExt1 hm4 => hJ1 0#64 m4 ⟨st1, .indet, hwf1, hExt1, Or.inl rfl,
        fun h => absurd h (by decide), by
          simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
          have hc := hcol3 (by framecalc using hm4 :
            (ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ _) m4)
          framecalc using hc⟩)
  intro _ ok1 mA ⟨st1, vt1, hwf1, hExt1, hok101, hvt1In, hmA⟩; dsimp only [Blocks.get_here]
  refine wp_join_vars1 (fun ok2 mB => ∃ (st2 : PoolState) (vt1s vt2 : ArbVal),
      st2.Wf ∧ st1.Extends st2 ∧ (ok2 = 0#64 ∨ ok2 = 1#64) ∧
      (ok2 = 1#64 → vt1s.contains (CReal.ofRat 16 * cAtan (CReal.ofRat (1 / 5))) ∧
        vt2.contains (cAtan (CReal.ofRat (1 / 239)))) ∧
      ((if ok2 = 1#64 then ArbSlot w ⋆ ArbAt st2 (w + 40#64) vt1s ⋆ ArbAt st2 (w + 80#64) vt2
        else region w 120) ⋆
        ArbCtxPtrs ctx poolPtr st2 (scrPtr + 120#64) (scrCap - 120) ⋆ ArbSlot res ⋆ R) mB)
    ?_ ?_; rotate_left
  · intro J2 hJ2; fbranch hok1Nz hok10; rotate_left
    · change ok1 = 0#64 at hok10; subst hok10
      simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmA
      wp_unfold; exact hJ2 0#64 mA ⟨st1, .indet, .indet, hwf1, PoolState.Extends.refl st1,
        Or.inl rfl, fun h => absurd h (by decide),
        by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; exact hmA⟩
    have h1 := hok101.resolve_left hok1Nz; subst h1; simp only [↓reduceIte] at hmA
    have hmU1 := arbUnaryPre_of_eq (by framecalc using hmA : (ArbAt st1 (w + 40#64) vt1 ⋆ _) mA)
    wp_unfold; refine wp_call_spec hMul2 ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, vt1, _, hwf1, hmU1, fun vt1s mB1 hsc1 _ _ hmB1 => ?_⟩
    dsimp only; unfold ArbUnaryRest at hmB1; simp only [↓reduceIte] at hmB1
    have hvt1sIn : vt1s.contains (CReal.ofRat 16 * cAtan (CReal.ofRat (1 / 5))) := by
      have h := hsc1 _ (hvt1In rfl)
      have hd : dyadicVal 1 (BitVec.signExtend 64 (4 : BitVec 32)).toInt = 16 := by
        rw [show (BitVec.signExtend 64 (4 : BitVec 32)).toInt = 4 by decide]
        unfold dyadicVal; simp [Rat.pow_succ, Rat.pow_zero]; grind
      rw [hd, CReal.mul_comm] at h; exact h
    refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, _, hwf1, by framecalc using hmB1, fun mB2 hmB2 => ?_⟩; dsimp only
    refine wp_join_group (fun xs ml => J2 xs ml)
      (fun _ _ _ h => by dsimp only [Blocks.get_here]; wp_unfold; exact h) fun _ hJ2p => ?_
    have hd239 : (BitVec.signExtend 64 (239 : BitVec 32)).toInt = 239 := by decide
    refine pi_machin_term_wp (dst := w + 80#64) (d := BitVec.signExtend 64 (239 : BitVec 32))
      (wp_ := prec + 24#64) (Rest := fun st' => ArbAt st' (w + 40#64) vt1s ⋆ ArbSlot res ⋆ R)
      hDivSi hAtanSmall hwf1 (by omega) hwpLe
      (fun {stA stB m'} hExt h => by
        have h1 := monoArb hExt (by framecalc using h : (ArbAt stA (w + 40#64) vt1s ⋆ _) m')
        framecalc using h1)
      (by framecalc using hmB2) (fun _ h => by wp_unfold; exact h)
      (fun _ h => by
        wp_unfold; rw [show BitVec.signExtend 64 (2 : BitVec 32) * 40 = 80#64 by decide]
        exact h)
      (fun st2 vt2 mB4 hwf2 hExt12 hvt2 hmB4 =>
        hJ2p (1#64, ()) mB4 (hJ2 1#64 mB4 ⟨st2, vt1s, vt2, hwf2, hExt12, Or.inr rfl,
          fun _ => ⟨hvt1sIn, by rw [hd239] at hvt2; exact hvt2⟩,
          by simp only [↓reduceIte]; framecalc using hmB4⟩))
      (fun st2 mB4 hwf2 hExt12 hmB4 => by
        have h := toArbSlot (by framecalc using hmB4 : (ArbAt st2 (w + 40#64) vt1s ⋆ _) mB4)
        exact hJ2p (0#64, ()) mB4 (hJ2 0#64 mB4 ⟨st2, .indet, .indet, hwf2, hExt12, Or.inl rfl,
          fun h => absurd h (by decide), by
            simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
            have hc := hcol3 (by framecalc using h :
              (ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ _) mB4)
            framecalc using hc⟩))
  intro _ ok2 mB ⟨st2, vt1s, vt2, hwf2, hExt2, hok201, h12In, hmB⟩; dsimp only [Blocks.get_here]
  have hExtAll2 := PoolState.Extends.trans hExt1 hExt2
  refine wp_join_vars1 (fun okF mF => ∃ (stF : PoolState) (vres : ArbVal),
      stF.Wf ∧ st2.Extends stF ∧ (okF = 0#64 ∨ okF = 1#64) ∧
      (okF = 1#64 → vres.contains cPi) ∧
      ((if okF = 1#64 then ArbAt stF res vres else ArbSlot res) ⋆
        ArbCtxPtrs ctx poolPtr stF (scrPtr + 120#64) (scrCap - 120) ⋆ region w 120 ⋆ R) mF)
    (fun _ okF mF ⟨stF, vres, hwfF, hExtF, hokF01, hpi, hmF⟩ => by
      dsimp only [Blocks.get_here]
      obtain ⟨hok1, hok2, hctxF⟩ := arbCtxPtrs_restore_after_sub (sz := 120) hcap58 hscrPos
        hscrFit h120Le (by framecalc using hmF :
          (ArbCtxPtrs ctx poolPtr stF (scrPtr + 120#64) (scrCap - 120) ⋆ region scrPtr 120 ⋆ _) mF)
      have hExtAll := PoolState.Extends.trans hExtAll2 hExtF
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      rcases hokF01 with rfl | rfl
      · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hctxF
        exact (hQ 0#64 stF .indet _ (Or.inl rfl) hwfF hExtAll).2 rfl (by framecalc using hctxF)
      · simp only [↓reduceIte] at hctxF
        exact (hQ 1#64 stF vres _ (Or.inr rfl) hwfF hExtAll).1 rfl (hpi rfl)
          (by framecalc using hctxF)) ?_
  intro Jf hJf; fbranch hok2Nz hok20; rotate_left
  · change ok2 = 0#64 at hok20; subst hok20
    simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmB
    wp_unfold; exact hJf 0#64 mB ⟨st2, .indet, hwf2, PoolState.Extends.refl st2, Or.inl rfl,
      fun h => absurd h (by decide),
      by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; framecalc using hmB⟩
  have h2 := hok201.resolve_left hok2Nz; subst h2; simp only [↓reduceIte] at hmB
  have hmU2 := arbUnaryPre_of_eq (by framecalc using hmB : (ArbAt st2 (w + 80#64) vt2 ⋆ _) mB)
  wp_unfold; refine wp_call_spec hMul2 ?_; dsimp only [vals, Arg.val]
  refine ⟨st2, vt2, _, hwf2, hmU2, fun vt2s mC hsc2 _ _ hmC => ?_⟩
  dsimp only; unfold ArbUnaryRest at hmC; simp only [↓reduceIte] at hmC
  have hvt2sIn : vt2s.contains (CReal.ofRat 4 * cAtan (CReal.ofRat (1 / 239))) := by
    have h := hsc2 _ (h12In rfl).2
    have hd : dyadicVal 1 (BitVec.signExtend 64 (2 : BitVec 32)).toInt = 4 := by
      rw [show (BitVec.signExtend 64 (2 : BitVec 32)).toInt = 2 by decide]
      unfold dyadicVal; simp [Rat.pow_succ, Rat.pow_zero]; grind
    rw [hd, CReal.mul_comm] at h; exact h
  have hr1 : res ≠ w + 40#64 := arbSlot_ne_arbAt_t
    (by framecalc using hmC : (ArbSlot res ⋆ ArbAt st2 (w + 40#64) vt1s ⋆ _) mC)
  have hr2 : res ≠ w + 80#64 := arbSlot_ne_arbAt_t
    (by framecalc using hmC : (ArbSlot res ⋆ ArbAt st2 (w + 80#64) vt2s ⋆ _) mC)
  have h12 : w + 40#64 ≠ w + 80#64 := arbAt_ne_arbAt_t
    (by framecalc using hmC : (ArbAt st2 (w + 40#64) vt1s ⋆ ArbAt st2 (w + 80#64) vt2s ⋆ _) mC)
  have hmBSub : (ArbBinPre st2 res (w + 40#64) (w + 80#64) vt1s vt2s ⋆
      ArbCtxPtrs ctx poolPtr st2 (scrPtr + 120#64) (scrCap - 120) ⋆ ArbSlot w ⋆ R) mC := by
    unfold ArbBinPre; simp only [hr1, hr2, h12, ↓reduceIte]; framecalc using hmC
  wp_unfold; refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
  refine ⟨poolPtr, scrPtr + 120#64, st2, scrCap - 120, vt1s, vt2s, _, hwf2,
    by framecalc using hmBSub, fun okF stF vres mF _ hwfF hExtF => ?_⟩
  have hSubDone : ∀ (okV : BitVec 64) (v' : ArbVal) (mF : Mem 64), (okV = 0#64 ∨ okV = 1#64) →
      (okV = 1#64 → v'.contains cPi) →
      (ArbCtxPtrs ctx poolPtr stF (scrPtr + 120#64) (scrCap - 120) ⋆
        (if okV = 1#64 then ArbAt stF res v' else ArbSlot res) ⋆
        ArbBinRest stF res (w + 40#64) (w + 80#64) vt1s vt2s ⋆ ArbSlot w ⋆ R) mF →
      wp Γ Q X (.jump Jf (Arg.var okV, ())) mF := fun okV v' mF h01 hpi hmF => by
    have h1 := binDisj hr1 hr2 h12
      (by framecalc using hmF : (ArbBinRest stF res (w + 40#64) (w + 80#64) vt1s vt2s ⋆ _) mF)
    have h1 := toArbSlot (by framecalc using h1 : (ArbAt stF (w + 40#64) _ ⋆ _) mF)
    have h1 := toArbSlot (by framecalc using h1 : (ArbAt stF (w + 80#64) _ ⋆ _) mF)
    wp_unfold; exact hJf okV mF ⟨stF, v', hwfF, hExtF, h01, hpi, by
      have hc := hcol3 (by framecalc using h1 :
        (ArbSlot w ⋆ ArbSlot (w + 40#64) ⋆ ArbSlot (w + 80#64) ⋆ _) mF)
      framecalc using hc⟩
  exact ⟨fun h1 hsub _ hmF => by
      subst h1; dsimp only; exact hSubDone 1#64 vres mF (Or.inr rfl)
        (fun _ => by rw [cPi_machin]; exact hsub _ _ (h12In rfl).1 hvt2sIn trivial)
        (by simp only [↓reduceIte]; framecalc using hmF),
    fun h0 hmF => by
      subst h0; dsimp only; exact hSubDone 0#64 .indet mF (Or.inl rfl)
        (fun h => absurd h (by decide))
        (by simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]; framecalc using hmF)⟩

end

end LeanQbe.T.Examples.Flint.Proofs
