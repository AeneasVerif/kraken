/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Spec.Mag
public import LeanQbe.T.Examples.Flint.Spec.Arb
public import LeanQbe.T.Examples.Flint.Spec.Arf
public import LeanQbe.T.Examples.Flint.Proofs.MagMath
public import LeanQbe.T.Examples.Flint.Proofs.ArfMath
public import LeanQbe.T.Examples.Flint.Proofs.ArfConv
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
public import LeanQbe.T.Examples.Flint.Proofs.RealGrind
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega

/-!
# Pure Complex Ball-Inclusion, Spatial, & Scratch Helpers for `acb` (`Flint/Proofs/AcbMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`) mathematical and separation-logic foundation supporting all
`32` FrameCalc WP proofs in `AcbCore.lean`, `AcbArith.lean`, and `AcbTrans.lean`:
1. `AcbCtxPtrs`, `ArbAt`/`ArbSlot`, `AcbAt`/`AcbSlot`, and `region` carving/collapsing helpers
   (`40` B `arb_t`, `80` B `acb_t`, `16` B `mag_t`), plus `wp_mag_set_at` / `wp_mag_sqrt_inplace`.
2. Pure `ArbVal` / `AcbVal` predicate and containment bridges (`isFinite`, `isExactZero`, `isReal`,
   `contains_zero`, `overlaps`, power-of-two scaling, fallback magnitude bounds).
3. Complete pure algebraic complex soundness (`add`, `sub`, `mul`, `mul_arb`, `inv`, `div`,
   `pow_ui`, `abs`, and all 6 branches of cancellation-free principal `acb_sqrt`).
4. `RealTransLaws` interface and all complex transcendental composition lemmas (`arg`, `exp`, `log`,
   `sin`, `cos`, `atan`, `atanh`).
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
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

public section

/-! ## 1. `ArbAt` / `AcbAt`, & Scratch Region Helpers -/

theorem acbCtxPtrs_sub_bounds {scrPtr : BitVec 64} {scrCap used : Nat}
    (hcap : scrCap < 2 ^ 58) (hpos : 0 < scrPtr.toNat) (hfit : scrPtr.toNat + scrCap < 2 ^ 64)
    (hle : used ≤ scrCap) :
    scrCap - used < 2 ^ 58 ∧
    0 < (scrPtr + BitVec.ofNat 64 used).toNat ∧
    (scrPtr + BitVec.ofNat 64 used).toNat + (scrCap - used) < 2 ^ 64 := by
  have hadd : (scrPtr + BitVec.ofNat 64 used).toNat = scrPtr.toNat + used := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega, by omega⟩

theorem arbAt_unpack {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p v ⋆ R) m) :
    ∃ (mv : ArfVal) (rv : Option Rat),
      (match v with
       | .ball b => mv = .finite b.mid ∧ rv = some b.rad
       | .indet => (∀ q, mv ≠ .finite q) ∨ rv = none) ∧
      (ArfAt st p mv ⋆ MagAt (p + 24#64) rv ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, ⟨mv, rv, hrel, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h0 : ((ArfAt st p mv ⋆ MagAt (p + 24#64) rv) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  cases v with
  | ball b => exact ⟨mv, rv, hrel, by framecalc using h0⟩
  | indet => exact ⟨mv, rv, hrel, by framecalc using h0⟩

theorem arbAt_pack {st : PoolState} {p : BitVec 64} {v : ArbVal} {mv : ArfVal} {rv : Option Rat}
    (hrel : match v with
            | .ball b => mv = .finite b.mid ∧ rv = some b.rad
            | .indet => (∀ q, mv ≠ .finite q) ∨ rv = none)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfAt st p mv ⋆ MagAt (p + 24#64) rv ⋆ R) m) :
    (ArbAt st p v ⋆ R) m := by
  have h0 : ((ArfAt st p mv ⋆ MagAt (p + 24#64) rv) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  cases v with
  | ball b => exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨mv, rv, hrel, hm1⟩, hm2⟩
  | indet => exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨mv, rv, hrel, hm1⟩, hm2⟩

theorem arfAt_to_slot_sep {st : PoolState} {p : BitVec 64} {v : ArfVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArfAt st p v ⋆ R) m) : (ArfSlot p ⋆ R) m :=
  sep_mono (fun _ h => arfAt_to_slot h) hm

theorem magAt_to_slot_sep {p : BitVec 64} {v : Option Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (MagAt p v ⋆ R) m) : (MagSlot p ⋆ R) m :=
  sep_mono (fun _ h => magAt_to_slot h) hm

theorem arbAt_to_slot {st : PoolState} {p : BitVec 64} {v : ArbVal} {m : Mem 64}
    (hm : ArbAt st p v m) : ArbSlot p m := by
  obtain ⟨mv, rv, _, hsep⟩ := hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hsep
  exact sep_iff.mpr ⟨m1, m2, hu, hd, arfAt_to_slot h1, magAt_to_slot h2⟩

theorem arbAt_to_slot_sep {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p v ⋆ R) m) : (ArbSlot p ⋆ R) m :=
  sep_mono (fun _ h => arbAt_to_slot h) hm

theorem arbSlot_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot p ⋆ R) m) : (ArfSlot p ⋆ MagSlot (p + 24#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hm
  have h0 : ((ArfSlot p ⋆ MagSlot (p + 24#64)) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  framecalc using h0

theorem arbSlot_pack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArfSlot p ⋆ MagSlot (p + 24#64) ⋆ R) m) : (ArbSlot p ⋆ R) m := by
  have h0 : ((ArfSlot p ⋆ MagSlot (p + 24#64)) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩

theorem acbAt_unpack {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbAt st p v ⋆ R) m) :
    (ArbAt st p v.1 ⋆ ArbAt st (p + 40#64) v.2 ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hm
  have h0 : ((ArbAt st p v.1 ⋆ ArbAt st (p + 40#64) v.2) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  framecalc using h0

theorem acbAt_pack {st : PoolState} {p : BitVec 64} {v1 v2 : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbAt st p v1 ⋆ ArbAt st (p + 40#64) v2 ⋆ R) m) :
    (AcbAt st p (v1, v2) ⋆ R) m := by
  have h0 : ((ArbAt st p v1 ⋆ ArbAt st (p + 40#64) v2) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩

theorem acbAt_to_slot {st : PoolState} {p : BitVec 64} {v : AcbVal} {m : Mem 64}
    (hm : AcbAt st p v m) : AcbSlot p m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hd, arbAt_to_slot h1, arbAt_to_slot h2⟩

theorem acbAt_to_slot_sep {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbAt st p v ⋆ R) m) : (AcbSlot p ⋆ R) m :=
  sep_mono (fun _ h => acbAt_to_slot h) hm

theorem acbSlot_unpack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbSlot p ⋆ R) m) : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ R) m := by
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hm
  have h0 : ((ArbSlot p ⋆ ArbSlot (p + 40#64)) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  framecalc using h0

theorem acbSlot_pack {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot p ⋆ ArbSlot (p + 40#64) ⋆ R) m) : (AcbSlot p ⋆ R) m := by
  have h0 : ((ArbSlot p ⋆ ArbSlot (p + 40#64)) ⋆ R) m := by framecalc using hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h0
  exact sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩

theorem region40_to_arbSlot {p : BitVec 64} {m : Mem 64} (hm : region p 40 m) :
    ArbSlot p m := by
  rw [show (40 : Nat) = 24 + 16 by decide, region_split (by decide)] at hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hd, region24_to_arfSlot h1, region16_to_magSlot h2⟩

theorem arbSlot_to_region40 {p : BitVec 64} {m : Mem 64} (hm : ArbSlot p m) :
    region p 40 m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  rw [show (40 : Nat) = 24 + 16 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, arfSlot_to_region24 h1, magSlot_to_region16 h2⟩

theorem arbSlot_to_region40_sep {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (ArbSlot p ⋆ R) m) : (region p 40 ⋆ R) m :=
  sep_mono (fun _ h => arbSlot_to_region40 h) hm

theorem arbAt_to_region40_sep {st : PoolState} {p : BitVec 64} {v : ArbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbAt st p v ⋆ R) m) : (region p 40 ⋆ R) m :=
  arbSlot_to_region40_sep (arbAt_to_slot_sep hm)

theorem region80_to_acbSlot {p : BitVec 64} {m : Mem 64} (hm : region p 80 m) :
    AcbSlot p m := by
  rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)] at hm
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, m2, hu, hd, region40_to_arbSlot h1, region40_to_arbSlot h2⟩

theorem acbSlot_to_region80 {p : BitVec 64} {m : Mem 64} (hm : AcbSlot p m) :
    region p 80 m := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
  rw [show (80 : Nat) = 40 + 40 by decide, region_split (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, arbSlot_to_region40 h1, arbSlot_to_region40 h2⟩

theorem acbSlot_to_region80_sep {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (AcbSlot p ⋆ R) m) : (region p 80 ⋆ R) m :=
  sep_mono (fun _ h => acbSlot_to_region80 h) hm

theorem acbAt_to_region80_sep {st : PoolState} {p : BitVec 64} {v : AcbVal}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbAt st p v ⋆ R) m) : (region p 80 ⋆ R) m :=
  acbSlot_to_region80_sep (acbAt_to_slot_sep hm)

theorem region_carve_arb {p : BitVec 64} {n : Nat} (hn : 40 + n ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p (40 + n) ⋆ R) m) :
    (ArbSlot p ⋆ region (p + 40#64) n ⋆ R) m := by
  rw [region_split hn] at hm
  have h1 := sep_mono (P' := ArbSlot p) (fun _ h => region40_to_arbSlot h)
    (by framecalc using hm : (region p 40 ⋆ (region (p + 40#64) n ⋆ R)) m)
  framecalc using h1

theorem region_collapse_arb {p : BitVec 64} {n : Nat} (hn : 40 + n ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ArbSlot p ⋆ region (p + 40#64) n ⋆ R) m) :
    (region p (40 + n) ⋆ R) m := by
  have h1 := arbSlot_to_region40_sep
    (by framecalc using hm : (ArbSlot p ⋆ (region (p + 40#64) n ⋆ R)) m)
  exact region_merge_step (a := 40) (b := n) hn (by framecalc using h1)

theorem region_carve_acb {p : BitVec 64} {n : Nat} (hn : 80 + n ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p (80 + n) ⋆ R) m) :
    (AcbSlot p ⋆ region (p + 80#64) n ⋆ R) m := by
  rw [region_split hn] at hm
  have h1 := sep_mono (P' := AcbSlot p) (fun _ h => region80_to_acbSlot h)
    (by framecalc using hm : (region p 80 ⋆ (region (p + 80#64) n ⋆ R)) m)
  framecalc using h1

theorem region_collapse_acb {p : BitVec 64} {n : Nat} (hn : 80 + n ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AcbSlot p ⋆ region (p + 80#64) n ⋆ R) m) :
    (region p (80 + n) ⋆ R) m := by
  have h1 := acbSlot_to_region80_sep
    (by framecalc using hm : (AcbSlot p ⋆ (region (p + 80#64) n ⋆ R)) m)
  exact region_merge_step (a := 80) (b := n) hn (by framecalc using h1)

theorem region_carve_mag {p : BitVec 64} {n : Nat} (hn : 16 + n ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p (16 + n) ⋆ R) m) :
    (MagSlot p ⋆ region (p + 16#64) n ⋆ R) m := by
  rw [region_split hn] at hm
  have h1 := sep_mono (P' := MagSlot p) (fun _ h => region16_to_magSlot h)
    (by framecalc using hm : (region p 16 ⋆ (region (p + 16#64) n ⋆ R)) m)
  framecalc using h1

theorem region_collapse_mag {p : BitVec 64} {n : Nat} (hn : 16 + n ≤ 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (MagSlot p ⋆ region (p + 16#64) n ⋆ R) m) :
    (region p (16 + n) ⋆ R) m := by
  have h1 := magSlot_to_region16_sep
    (by framecalc using hm : (MagSlot p ⋆ (region (p + 16#64) n ⋆ R)) m)
  exact region_merge_step (a := 16) (b := n) hn (by framecalc using h1)

theorem magAt_nonneg {p : BitVec 64} {q : Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (MagAt p (some q) ⋆ R) m) : 0 ≤ q := by
  obtain ⟨_, _, hwf, hval, _, _, _⟩ := magAt_load_pair_ops hm
  exact magVal_nonneg hwf hval

theorem wp_mag_set_at {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {res x : BitVec 64} {vx : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hMagSet : Γ.Has "mag_set" magSetSpec)
    (hm : (MagSlot res ⋆ MagAt x vx ⋆ R) m)
    {k : Tup Val [] → Expr Val Cont rs}
    (hk : ∀ m', (MagAt res vx ⋆ MagAt x vx ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "mag_set"
      (Arg.var res, Arg.var x, ()) k) m := by
  obtain ⟨xm, xe, hwx, hvx, hldx0, hldx1, _⟩ :=
    magAt_load_pair_ops (by framecalc using hm : (MagAt x vx ⋆ _) m)
  refine wp_call_spec hMagSet ?_; dsimp only [vals, Arg.val]
  refine ⟨xm, xe, MagAt x vx ⋆ R, hldx0, hldx1, hwx, by framecalc using hm, fun m' hm' => ?_⟩
  rw [hvx] at hm'
  exact hk m' (by framecalc using hm')

theorem wp_mag_sqrt_inplace {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {z : BitVec 64} {vz : Option Rat} {R : Mem 64 → Prop} {m : Mem 64}
    (hMagSqrt : Γ.Has "mag_sqrt" magSqrtSpec)
    (hm : (MagAt z vz ⋆ R) m)
    {k : Tup Val [] → Expr Val Cont rs}
    (hk : ∀ vz' m', magSqrtUpper vz vz' → (MagAt z vz' ⋆ R) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "mag_sqrt"
      (Arg.var z, Arg.var z, ()) k) m := by
  obtain ⟨zm, ze, hwz, hvz, hldz0, hldz1, hslotZ⟩ := magAt_load_pair_ops hm
  refine wp_call_spec hMagSqrt ?_; dsimp only [vals, Arg.val]
  refine ⟨zm, ze, R, hldz0, hldz1, hwz, hslotZ, fun vz' m' hup hm' => ?_⟩
  rw [hvz] at hup
  exact hk vz' m' hup hm'

/-! ## 2. `ArbVal` / `AcbVal` Core Containment & Predicate Lemmas -/

theorem bool_true_of_ite64_ne_zero {b : Bool} (h : (if b then 1#64 else 0#64) ≠ 0#64) :
    b = true := by
  cases b
  · exact absurd rfl h
  · rfl

theorem bool_false_of_ite64_eq_zero {b : Bool} (h : (if b then 1#64 else 0#64) = 0#64) :
    b = false := by
  cases b
  · rfl
  · exact absurd h (by decide)

theorem arbVal_contains_indet (x : CReal) : ArbVal.indet.contains x := trivial

theorem acbVal_contains_indet (w : CComplex) :
    AcbVal.contains w (ArbVal.indet, ArbVal.indet) :=
  ⟨trivial, trivial⟩

theorem arbVal_contains_point_iff (q : Rat) (x : CReal) :
    (ArbVal.ball (RatBall.point q)).contains x ↔ x = CReal.ofRat q := by
  simp only [ArbVal.contains, CReal.inBall, RatBall.point]
  have h1 : q - 0 = q := by grind
  have h2 : q + 0 = q := by grind
  rw [h1, h2]
  exact ⟨fun ⟨hlo, hhi⟩ => CReal.le_antisymm hhi hlo,
         fun h => h ▸ ⟨CReal.le_refl _, CReal.le_refl _⟩⟩

theorem arbVal_contains_zero_point : (ArbVal.ball (RatBall.point 0)).contains 0 :=
  (arbVal_contains_point_iff 0 0).mpr rfl

theorem arbVal_contains_one_point : (ArbVal.ball (RatBall.point 1)).contains 1 :=
  (arbVal_contains_point_iff 1 1).mpr rfl

theorem acbVal_contains_zero_point :
    AcbVal.contains (0, 0) (ArbVal.ball (RatBall.point 0), ArbVal.ball (RatBall.point 0)) :=
  ⟨arbVal_contains_zero_point, arbVal_contains_zero_point⟩

theorem acbVal_contains_one_point :
    AcbVal.contains (1, 0) (ArbVal.ball (RatBall.point 1), ArbVal.ball (RatBall.point 0)) :=
  ⟨arbVal_contains_one_point, arbVal_contains_zero_point⟩

theorem acbVal_contains_onei_point :
    AcbVal.contains (0, 1) (ArbVal.ball (RatBall.point 0), ArbVal.ball (RatBall.point 1)) :=
  ⟨arbVal_contains_zero_point, arbVal_contains_one_point⟩

theorem acbVal_not_contains_zero_of_part {v : AcbVal}
    (h : ¬ v.1.contains 0 ∨ ¬ v.2.contains 0) : ¬ v.contains (0, 0) := by
  intro h0
  rcases h with h1 | h2
  · exact h1 h0.1
  · exact h2 h0.2

theorem acbVal_disjoint_of_part {vx vy : AcbVal}
    (h : (∀ r : CReal, ¬ (vx.1.contains r ∧ vy.1.contains r)) ∨
         (∀ r : CReal, ¬ (vx.2.contains r ∧ vy.2.contains r))) :
    ∀ w : CComplex, ¬ (vx.contains w ∧ vy.contains w) := by
  intro w ⟨hx, hy⟩
  rcases h with h1 | h2
  · exact h1 w.1 ⟨hx.1, hy.1⟩
  · exact h2 w.2 ⟨hx.2, hy.2⟩

theorem dyadicVal_one_neg1 : dyadicVal 1 (-1) = 1 / 2 := by
  unfold dyadicVal; grind

theorem dyadicVal_one_pos1 : dyadicVal 1 1 = 2 := by
  unfold dyadicVal; grind

theorem creal_mul_dyadic_neg1 (x : CReal) :
    x * CReal.ofRat (dyadicVal 1 (-1)) = CReal.ofRat (1 / 2) * x := by
  rw [dyadicVal_one_neg1]; grind

theorem creal_mul_dyadic_pos1 (x : CReal) :
    x * CReal.ofRat (dyadicVal 1 1) = CReal.ofRat 2 * x := by
  rw [dyadicVal_one_pos1]; grind

theorem bv64_sext32_neg1_toInt : (BitVec.signExtend 64 (-1 : BitVec 32)).toInt = -1 := by decide

theorem arb_fallback_mag_upper {v : ArbVal} {mv : ArfVal} {rv m1 m2 : Option Rat}
    (hrel : match v with
            | .ball b => mv = .finite b.mid ∧ rv = some b.rad
            | .indet => (∀ q, mv ≠ .finite q) ∨ rv = none)
    (hm1 : magLe mv.absMagOpt m1)
    (hm2 : magLe (magAddOpt m1 rv) m2)
    {R : Rat} (hm2Eq : m2 = some R) :
    ∃ b : RatBall, v = .ball b ∧
      ∀ x : CReal, v.contains x → -CReal.ofRat R ≤ x ∧ x ≤ CReal.ofRat R := by
  subst hm2Eq
  cases v with
  | indet =>
    exfalso
    rcases hrel with hnf | hrv
    · have hopt : mv.absMagOpt = none := by
        cases mv with
        | finite q => exact absurd rfl (hnf q)
        | posInf => rfl
        | negInf => rfl
        | nan => rfl
      rw [hopt] at hm1
      cases m1 with
      | none => simp [magAddOpt, magLe] at hm2
      | some _ => exact hm1
    · rw [hrv] at hm2
      cases m1 <;> simp [magAddOpt, magLe] at hm2
  | ball b =>
    obtain ⟨rfl, rfl⟩ := hrel
    cases m1 with
    | none => simp [magAddOpt, magLe] at hm2
    | some s1 =>
      simp only [ArfVal.absMagOpt, magLe] at hm1
      simp only [magAddOpt, magLe] at hm2
      refine ⟨b, rfl, fun x hx => ?_⟩
      simp only [ArbVal.contains, CReal.inBall] at hx
      have hloRat : -R ≤ b.mid - b.rad := by
        unfold Rat.abs at hm1; split at hm1 <;> grind
      have hhiRat : b.mid + b.rad ≤ R := by
        unfold Rat.abs at hm1; split at hm1 <;> grind
      have hlo := (CReal.ofRat_le_iff (-R) (b.mid - b.rad)).mpr hloRat
      have hhi := (CReal.ofRat_le_iff (b.mid + b.rad) R).mpr hhiRat
      rw [CReal.ofRat_neg] at hlo
      exact ⟨CReal.le_trans hlo hx.1, CReal.le_trans hx.2 hhi⟩

theorem arb_zero_mag_ball_contains {R : Rat} (hR : 0 ≤ R) {x : CReal}
    (hlo : -CReal.ofRat R ≤ x) (hhi : x ≤ CReal.ofRat R) :
    (ArbVal.ball ⟨0, R, hR⟩).contains x := by
  simp only [ArbVal.contains, CReal.inBall]
  have h1 : (0 : Rat) - R = -R := by grind
  have h2 : (0 : Rat) + R = R := by grind
  rw [h1, h2, CReal.ofRat_neg]
  exact ⟨hlo, hhi⟩

/-! ## 3. Pure Algebraic Complex Arithmetic & Square Root Soundness -/

theorem cComplex_normSq_ne_zero {w : CComplex} (hw : w ≠ (0, 0)) :
    w.1 * w.1 + w.2 * w.2 ≠ 0 :=
  fun h0 => hw (CComplex.normSq_eq_zero_iff.mp h0)

theorem cComplex_normSq_pos {w : CComplex} (hw : w ≠ (0, 0)) :
    (0 : CReal) < w.1 * w.1 + w.2 * w.2 :=
  ⟨CReal.add_nonneg (CReal.sq_nonneg w.1) (CReal.sq_nonneg w.2),
   (cComplex_normSq_ne_zero hw).symm⟩

theorem cComplexInv_real_eq {a : CReal} (ha : a ≠ 0) :
    cComplexInv (a, 0) = (1 / a, 0) := by
  unfold cComplexInv
  apply Prod.ext <;> dsimp only <;> grind

theorem cComplexDiv_real_eq {u : CComplex} {c : CReal} (hc : c ≠ 0) :
    cComplexDiv u (c, 0) = (u.1 / c, u.2 / c) := by
  unfold cComplexDiv cComplexInv CComplex.cMul
  apply Prod.ext <;> dsimp only <;> grind

theorem cComplexDiv_general_eq (u v : CComplex) :
    cComplexDiv u v =
      ((u.1 * v.1 + u.2 * v.2) / (v.1 * v.1 + v.2 * v.2),
       (u.2 * v.1 - u.1 * v.2) / (v.1 * v.1 + v.2 * v.2)) := by
  unfold cComplexDiv cComplexInv CComplex.cMul
  apply Prod.ext <;> dsimp only <;> grind

theorem cComplexPow_zero (z : CComplex) : cComplexPow z 0 = (1, 0) := rfl

theorem cComplexPow_one (z : CComplex) : cComplexPow z 1 = z := by
  simp only [cComplexPow]
  exact CComplex.one_cMul z

theorem cComplexPow_add (z : CComplex) (m n : Nat) :
    cComplexPow z (m + n) = CComplex.cMul (cComplexPow z m) (cComplexPow z n) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, cComplexPow]
    exact (CComplex.cMul_one _).symm
  | succ k ih =>
    rw [Nat.add_succ, cComplexPow, cComplexPow, ih, CComplex.cMul_assoc]

theorem cSqrt_zero : cSqrt 0 = 0 := cSqrt_zero_eq

theorem cSqrt_one : cSqrt 1 = 1 := by
  apply CReal.eq_of_sq_eq (cSqrt_nonneg 1) CReal.zero_lt_one.1
  rw [cSqrt_mul_self CReal.zero_lt_one.1, CReal.mul_one]

theorem creal_inv_pos {x : CReal} (hx : (0 : CReal) < x) : (0 : CReal) < x⁻¹ := by
  cases CReal.le_total 0 x⁻¹ with
  | inl h =>
    refine ⟨h, fun h0 => ?_⟩
    have hc := CReal.mul_inv_cancel hx.2.symm
    rw [← h0, CReal.mul_zero] at hc
    exact CReal.one_ne_zero hc.symm
  | inr h =>
    have hm := CReal.mul_le_mul_of_nonneg_left h hx.1
    rw [CReal.mul_inv_cancel hx.2.symm, CReal.mul_zero] at hm
    exact absurd hm (fun hle =>
      CReal.one_ne_zero (CReal.le_antisymm hle CReal.zero_lt_one.1))

theorem creal_div_pos {a b : CReal} (ha : (0 : CReal) < a) (hb : (0 : CReal) < b) :
    (0 : CReal) < a / b := by
  rw [CReal.div_eq_mul_inv]
  have h := CReal.mul_lt_mul_of_pos_right ha (creal_inv_pos hb)
  rwa [CReal.zero_mul] at h

theorem cSqrt_sq_of_nonneg {x : CReal} (hx : 0 ≤ x) : cSqrt (x * x) = x := by
  apply CReal.eq_of_sq_eq (cSqrt_nonneg _) hx
  exact cSqrt_mul_self (CReal.sq_nonneg x)

theorem cSqrt_sq_of_nonpos {x : CReal} (hx : x ≤ 0) : cSqrt (x * x) = -x := by
  have hnn : 0 ≤ -x := by grind
  apply CReal.eq_of_sq_eq (cSqrt_nonneg _) hnn
  rw [cSqrt_mul_self (CReal.sq_nonneg x)]; grind

theorem cSqrt_pos_of_pos {x : CReal} (hx : (0 : CReal) < x) : (0 : CReal) < cSqrt x := by
  refine ⟨cSqrt_nonneg x, fun h0 => ?_⟩
  have hsq := cSqrt_mul_self hx.1
  rw [← h0, CReal.zero_mul] at hsq
  exact hx.2 hsq

theorem cSqrt_le_of_nonneg_le_sq {x y : CReal} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y * y) :
    cSqrt x ≤ y := by
  cases CReal.le_total (cSqrt x) y with
  | inl h => exact h
  | inr h =>
    have hsq : y * y ≤ cSqrt x * cSqrt x :=
      CReal.le_trans (CReal.mul_le_mul_of_nonneg_left h hy)
        (CReal.mul_le_mul_of_nonneg_right h (cSqrt_nonneg x))
    rw [cSqrt_mul_self hx] at hsq
    have heq : cSqrt x * cSqrt x = y * y := by
      rw [cSqrt_mul_self hx]; exact CReal.le_antisymm hxy hsq
    rw [CReal.eq_of_sq_eq (cSqrt_nonneg x) hy heq]
    exact CReal.le_refl y

theorem cComplexAbs_nonneg (w : CComplex) : 0 ≤ cComplexAbs w :=
  cSqrt_nonneg _

theorem cComplexAbs_sq (w : CComplex) :
    cComplexAbs w * cComplexAbs w = w.1 * w.1 + w.2 * w.2 :=
  cSqrt_mul_self (CReal.add_nonneg (CReal.sq_nonneg w.1) (CReal.sq_nonneg w.2))

theorem cComplexAbs_ge_re (w : CComplex) : w.1 ≤ cComplexAbs w := by
  cases CReal.le_total 0 w.1 with
  | inl hnn =>
    have hsq : w.1 * w.1 ≤ cComplexAbs w * cComplexAbs w := by
      rw [cComplexAbs_sq]; have := CReal.sq_nonneg w.2; grind
    have hle := cSqrt_le_of_nonneg_le_sq (CReal.sq_nonneg w.1) (cComplexAbs_nonneg w) hsq
    rwa [cSqrt_sq_of_nonneg hnn] at hle
  | inr hnp => exact CReal.le_trans hnp (cComplexAbs_nonneg w)

theorem cComplexAbs_ge_neg_re (w : CComplex) : -w.1 ≤ cComplexAbs w := by
  have h := cComplexAbs_ge_re (-w.1, w.2)
  have heq : cComplexAbs (-w.1, w.2) = cComplexAbs w := by
    unfold cComplexAbs; congr 1; dsimp only; grind
  rwa [heq] at h

theorem cComplexSqrt_zero : cComplexSqrt (0, 0) = (0, 0) := by
  unfold cComplexSqrt cComplexAbs
  have h0 : (0 : CReal) * 0 + 0 * 0 = 0 := by grind
  have hr : cSqrt ((0 : CReal) * 0 + 0 * 0) = 0 := by rw [h0, cSqrt_zero]
  have h1 : CReal.ofRat (1 / 2) * (cSqrt ((0 : CReal) * 0 + 0 * 0) + 0) = 0 := by rw [hr]; grind
  have h2 : CReal.ofRat (1 / 2) * (cSqrt ((0 : CReal) * 0 + 0 * 0) - 0) = 0 := by rw [hr]; grind
  dsimp only
  simp only [CReal.le_refl, ↓reduceIte]
  rw [h1, h2, cSqrt_zero]

theorem cComplexSqrt_real_pos {a : CReal} (ha : (0 : CReal) < a) :
    cComplexSqrt (a, 0) = (cSqrt a, 0) := by
  unfold cComplexSqrt cComplexAbs
  have hsq : a * a + (0 : CReal) * 0 = a * a := by grind
  have hr : cSqrt (a * a + (0 : CReal) * 0) = a := by rw [hsq]; exact cSqrt_sq_of_nonneg ha.1
  have h1 : CReal.ofRat (1 / 2) * (cSqrt (a * a + (0 : CReal) * 0) + a) = a := by rw [hr]; grind
  have h2 : CReal.ofRat (1 / 2) * (cSqrt (a * a + (0 : CReal) * 0) - a) = 0 := by rw [hr]; grind
  dsimp only
  simp only [CReal.le_refl, ↓reduceIte]
  rw [h1, h2, cSqrt_zero]

theorem cComplexSqrt_real_neg {a : CReal} (ha : a < 0) :
    cComplexSqrt (a, 0) = (0, cSqrt (-a)) := by
  unfold cComplexSqrt cComplexAbs
  have hsq : a * a + (0 : CReal) * 0 = a * a := by grind
  have hr : cSqrt (a * a + (0 : CReal) * 0) = -a := by rw [hsq]; exact cSqrt_sq_of_nonpos ha.1
  have h1 : CReal.ofRat (1 / 2) * (cSqrt (a * a + (0 : CReal) * 0) + a) = 0 := by rw [hr]; grind
  have h2 : CReal.ofRat (1 / 2) * (cSqrt (a * a + (0 : CReal) * 0) - a) = -a := by rw [hr]; grind
  dsimp only
  simp only [CReal.le_refl, ↓reduceIte]
  rw [h1, h2, cSqrt_zero]

theorem cComplexSqrt_uv_prod (w : CComplex) :
    let r := cComplexAbs w
    let u := cSqrt (CReal.ofRat (1 / 2) * (r + w.1))
    let v := cSqrt (CReal.ofRat (1 / 2) * (r - w.1))
    (0 ≤ w.2 → CReal.ofRat 2 * u * v = w.2) ∧
    (w.2 < 0 → CReal.ofRat 2 * u * v = -w.2) := by
  dsimp only
  let r := cComplexAbs w
  let u := cSqrt (CReal.ofRat (1 / 2) * (r + w.1))
  let v := cSqrt (CReal.ofRat (1 / 2) * (r - w.1))
  have hrp : 0 ≤ CReal.ofRat (1 / 2) * (r + w.1) := by
    have := cComplexAbs_ge_neg_re w
    have h1 : 0 ≤ r + w.1 := by grind
    exact CReal.mul_nonneg ((CReal.ofRat_le_iff 0 (1 / 2)).mpr (by grind)) h1
  have hrm : 0 ≤ CReal.ofRat (1 / 2) * (r - w.1) := by
    have := cComplexAbs_ge_re w
    have h1 : 0 ≤ r - w.1 := by grind
    exact CReal.mul_nonneg ((CReal.ofRat_le_iff 0 (1 / 2)).mpr (by grind)) h1
  have hu2 : u * u = CReal.ofRat (1 / 2) * (r + w.1) := cSqrt_mul_self hrp
  have hv2 : v * v = CReal.ofRat (1 / 2) * (r - w.1) := cSqrt_mul_self hrm
  have hr2 : r * r = w.1 * w.1 + w.2 * w.2 := cComplexAbs_sq w
  have h2uv_nn : 0 ≤ CReal.ofRat 2 * u * v :=
    CReal.mul_nonneg
      (CReal.mul_nonneg ((CReal.ofRat_le_iff 0 2).mpr (by decide)) (cSqrt_nonneg _))
      (cSqrt_nonneg _)
  have h2uv_sq : (CReal.ofRat 2 * u * v) * (CReal.ofRat 2 * u * v) = w.2 * w.2 := by grind
  constructor
  · intro him; exact CReal.eq_of_sq_eq h2uv_nn him h2uv_sq
  · intro him
    have hnn : 0 ≤ -w.2 := by grind
    exact CReal.eq_of_sq_eq h2uv_nn hnn (by grind)

theorem cComplexSqrt_right_formula {w : CComplex}
    (hs : (0 : CReal) < CReal.ofRat (1 / 2) * (cComplexAbs w + w.1)) :
    let u := cSqrt (CReal.ofRat (1 / 2) * (cComplexAbs w + w.1))
    CReal.ofRat 2 * u ≠ 0 ∧ cComplexSqrt w = (u, w.2 / (CReal.ofRat 2 * u)) := by
  dsimp only
  let u := cSqrt (CReal.ofRat (1 / 2) * (cComplexAbs w + w.1))
  let v := cSqrt (CReal.ofRat (1 / 2) * (cComplexAbs w - w.1))
  have huPos : (0 : CReal) < u := cSqrt_pos_of_pos hs
  have h2uNe : CReal.ofRat 2 * u ≠ 0 := by
    have h2 : (0 : CReal) < CReal.ofRat 2 := (CReal.ofRat_lt_iff 0 2).mpr (by decide)
    exact (CReal.mul_lt_mul_of_pos_left huPos h2 |> fun h => by
      rw [CReal.mul_zero] at h; exact h.2.symm)
  obtain ⟨hpos, hneg⟩ := cComplexSqrt_uv_prod w
  refine ⟨h2uNe, ?_⟩
  unfold cComplexSqrt; dsimp only
  by_cases him : 0 ≤ w.2
  · simp only [him, ↓reduceIte]
    refine Prod.ext rfl ?_
    have heq := hpos him
    grind
  · simp only [him, ↓reduceIte]
    refine Prod.ext rfl ?_
    have hlt : w.2 < 0 :=
      ⟨(CReal.le_total 0 w.2).resolve_left him, fun h0 => him (h0 ▸ CReal.le_refl 0)⟩
    have heq := hneg hlt
    grind

theorem cComplexSqrt_imag_pos_formula {w : CComplex}
    (him : (0 : CReal) < w.2)
    (hs : (0 : CReal) < CReal.ofRat (1 / 2) * (cComplexAbs w - w.1)) :
    let v := cSqrt (CReal.ofRat (1 / 2) * (cComplexAbs w - w.1))
    CReal.ofRat 2 * v ≠ 0 ∧ cComplexSqrt w = (w.2 / (CReal.ofRat 2 * v), v) := by
  dsimp only
  let u := cSqrt (CReal.ofRat (1 / 2) * (cComplexAbs w + w.1))
  let v := cSqrt (CReal.ofRat (1 / 2) * (cComplexAbs w - w.1))
  have hvPos : (0 : CReal) < v := cSqrt_pos_of_pos hs
  have h2vNe : CReal.ofRat 2 * v ≠ 0 := by
    have h2 : (0 : CReal) < CReal.ofRat 2 := (CReal.ofRat_lt_iff 0 2).mpr (by decide)
    exact (CReal.mul_lt_mul_of_pos_left hvPos h2 |> fun h => by
      rw [CReal.mul_zero] at h; exact h.2.symm)
  have hprod := (cComplexSqrt_uv_prod w).1 him.1
  refine ⟨h2vNe, ?_⟩
  unfold cComplexSqrt; dsimp only
  simp only [him.1, ↓reduceIte]
  refine Prod.ext ?_ rfl
  grind

theorem cComplexSqrt_imag_neg_formula {w : CComplex}
    (him : w.2 < 0)
    (hs : (0 : CReal) < CReal.ofRat (1 / 2) * (cComplexAbs w - w.1)) :
    let v := -cSqrt (CReal.ofRat (1 / 2) * (cComplexAbs w - w.1))
    CReal.ofRat 2 * v ≠ 0 ∧ cComplexSqrt w = (w.2 / (CReal.ofRat 2 * v), v) := by
  dsimp only
  let u := cSqrt (CReal.ofRat (1 / 2) * (cComplexAbs w + w.1))
  let v0 := cSqrt (CReal.ofRat (1 / 2) * (cComplexAbs w - w.1))
  have hvPos : (0 : CReal) < v0 := cSqrt_pos_of_pos hs
  have h2vNe : CReal.ofRat 2 * (-v0) ≠ 0 := by
    have h2 : (0 : CReal) < CReal.ofRat 2 := (CReal.ofRat_lt_iff 0 2).mpr (by decide)
    have hp : (0 : CReal) < CReal.ofRat 2 * v0 := by
      have := CReal.mul_lt_mul_of_pos_left hvPos h2; rwa [CReal.mul_zero] at this
    intro h0; exact hp.2 (by grind)
  have hprod := (cComplexSqrt_uv_prod w).2 him
  have hnle : ¬ (0 : CReal) ≤ w.2 := fun h => him.2 (CReal.le_antisymm him.1 h)
  refine ⟨h2vNe, ?_⟩
  unfold cComplexSqrt; dsimp only
  simp only [hnle, ↓reduceIte]
  refine Prod.ext ?_ rfl
  grind

theorem cComplexSqrt_fallback_contains {w : CComplex} {R : Rat} (hR : 0 ≤ R)
    (hr : cComplexAbs w ≤ CReal.ofRat (R * R)) :
    AcbVal.contains (cComplexSqrt w) (ArbVal.ball ⟨0, R, hR⟩, ArbVal.ball ⟨0, R, hR⟩) := by
  let r := cComplexAbs w
  let u := cSqrt (CReal.ofRat (1 / 2) * (r + w.1))
  let v := cSqrt (CReal.ofRat (1 / 2) * (r - w.1))
  have hRcr : (0 : CReal) ≤ CReal.ofRat R := (CReal.ofRat_le_iff 0 R).mpr hR
  have hhalf : (0 : CReal) ≤ CReal.ofRat (1 / 2) := (CReal.ofRat_le_iff 0 (1 / 2)).mpr (by grind)
  have hre1 : w.1 ≤ r := cComplexAbs_ge_re w
  have hre2 : -w.1 ≤ r := cComplexAbs_ge_neg_re w
  have hu_nn : 0 ≤ CReal.ofRat (1 / 2) * (r + w.1) :=
    CReal.mul_nonneg hhalf (by grind)
  have hv_nn : 0 ≤ CReal.ofRat (1 / 2) * (r - w.1) :=
    CReal.mul_nonneg hhalf (by grind)
  have hu_le_r : CReal.ofRat (1 / 2) * (r + w.1) ≤ CReal.ofRat R * CReal.ofRat R := by
    have h1 := CReal.mul_le_mul_of_nonneg_left (show r + w.1 ≤ r + r by grind) hhalf
    have h2 : CReal.ofRat (1 / 2) * (r + r) = r := by grind
    rw [h2] at h1; rw [← CReal.ofRat_mul]; exact CReal.le_trans h1 hr
  have hv_le_r : CReal.ofRat (1 / 2) * (r - w.1) ≤ CReal.ofRat R * CReal.ofRat R := by
    have h1 := CReal.mul_le_mul_of_nonneg_left (show r - w.1 ≤ r + r by grind) hhalf
    have h2 : CReal.ofRat (1 / 2) * (r + r) = r := by grind
    rw [h2] at h1; rw [← CReal.ofRat_mul]; exact CReal.le_trans h1 hr
  have hu_le : u ≤ CReal.ofRat R := cSqrt_le_of_nonneg_le_sq hu_nn hRcr hu_le_r
  have hv_le : v ≤ CReal.ofRat R := cSqrt_le_of_nonneg_le_sq hv_nn hRcr hv_le_r
  have hu0 : 0 ≤ u := cSqrt_nonneg _
  have hv0 : 0 ≤ v := cSqrt_nonneg _
  unfold cComplexSqrt; dsimp only
  by_cases him : 0 ≤ w.2
  · simp only [him, ↓reduceIte]
    exact ⟨arb_zero_mag_ball_contains hR (by grind) hu_le,
           arb_zero_mag_ball_contains hR (by grind) hv_le⟩
  · simp only [him, ↓reduceIte]
    exact ⟨arb_zero_mag_ball_contains hR (by grind) hu_le,
           arb_zero_mag_ball_contains hR (by grind) (by grind)⟩

/-! ## 4. `RealTransLaws` & Complex Transcendental Composition Lemmas -/

/-- Minimal `Ref/Real.lean` real transcendental identities needed to connect `cComplex*` to
`cExp`/`cSin`/`cCos`/`cLog`/`cAtan`/`cAtanh`/`cPi` (provable purely over `Ref/Real.lean`). -/
structure RealTransLaws : Prop where
  cPi_nonneg : (0 : CReal) ≤ cPi
  cExp_zero : cExp 0 = 1
  cExp_mul_neg : ∀ x : CReal, cExp x * cExp (-x) = 1
  cSin_zero : cSin 0 = 0
  cCos_zero : cCos 0 = 1
  cAtan_zero : cAtan 0 = 0
  cAtan_neg : ∀ x : CReal, cAtan (-x) = -cAtan x
  cAtan_nonneg : ∀ x : CReal, 0 ≤ x → 0 ≤ cAtan x
  cAtan_le_half_pi : ∀ x : CReal, cAtan x ≤ CReal.ofRat (1 / 2) * cPi
  cAtan_add_inv : ∀ u : CReal, (0 : CReal) < u →
    cAtan u + cAtan (1 / u) = CReal.ofRat (1 / 2) * cPi
  cAtan_double_arg : ∀ a : CReal,
    cComplexArg ((1 - a * a) / (1 + a * a), (CReal.ofRat 2 * a) / (1 + a * a)) =
      CReal.ofRat 2 * cAtan a
  cLog_one : cLog 1 = 0
  cLog_cSqrt : ∀ x : CReal, (0 : CReal) < x → cLog (cSqrt x) = CReal.ofRat (1 / 2) * cLog x
  cAtanh_eq_half_log : ∀ x : CReal, -(1 : CReal) < x → x < 1 →
    cAtanh x = CReal.ofRat (1 / 2) * cLog ((1 + x) / (1 - x))

theorem cAtan_ge_neg_half_pi (hT : RealTransLaws) (x : CReal) :
    -(CReal.ofRat (1 / 2) * cPi) ≤ cAtan x := by
  have h := hT.cAtan_le_half_pi (-x)
  rw [hT.cAtan_neg] at h
  grind

theorem cAtan_nonpos (hT : RealTransLaws) {x : CReal} (hx : x ≤ 0) : cAtan x ≤ 0 := by
  have h := hT.cAtan_nonneg (-x) (by grind)
  rw [hT.cAtan_neg] at h
  grind

theorem cComplexArg_zero : cComplexArg (0, 0) = 0 := by
  unfold cComplexArg; dsimp only
  have h0 : ¬ ((0 : CReal) < 0) := fun h => h.2 rfl
  simp only [h0, ↓reduceIte]

theorem cComplexArg_pos_real_zero_imag (hT : RealTransLaws) {a : CReal} (ha : (0 : CReal) < a) :
    cComplexArg (a, 0) = 0 := by
  unfold cComplexArg; dsimp only
  simp only [ha, ↓reduceIte]
  have h0 : (0 : CReal) / a = 0 := by grind
  rw [h0, hT.cAtan_zero]

theorem cComplexArg_pos_real {w : CComplex} (hre : (0 : CReal) < w.1) :
    cComplexArg w = cAtan (w.2 / w.1) := by
  unfold cComplexArg
  simp only [hre, ↓reduceIte]

theorem cComplexArg_pos_imag (hT : RealTransLaws) {w : CComplex} (him : (0 : CReal) < w.2) :
    cComplexArg w = CReal.ofRat (1 / 2) * cPi - cAtan (w.1 / w.2) := by
  unfold cComplexArg
  by_cases h1 : (0 : CReal) < w.1
  · simp only [h1, ↓reduceIte]
    have hu : (0 : CReal) < w.1 / w.2 := creal_div_pos h1 him
    have hinv_eq : 1 / (w.1 / w.2) = w.2 / w.1 := by
      have h1ne : w.1 ≠ 0 := h1.2.symm
      have h2ne : w.2 ≠ 0 := him.2.symm
      grind
    have hsum := hT.cAtan_add_inv (w.1 / w.2) hu
    rw [hinv_eq] at hsum; grind
  · simp only [h1, ↓reduceIte]
    by_cases h2 : w.1 < 0
    · simp only [h2, him.1, ↓reduceIte]
      have hu : (0 : CReal) < (-w.1) / w.2 := creal_div_pos (by grind) him
      have hsum := hT.cAtan_add_inv ((-w.1) / w.2) hu
      have h1ne : w.1 ≠ 0 := h2.2
      have h2ne : w.2 ≠ 0 := him.2.symm
      have he1 : w.1 / w.2 = -((-w.1) / w.2) := by grind
      have he2 : w.2 / w.1 = -(1 / ((-w.1) / w.2)) := by grind
      rw [he1, he2, hT.cAtan_neg, hT.cAtan_neg]; grind
    · simp only [h2, him, ↓reduceIte]
      have hw10 : w.1 = 0 := by
        cases CReal.le_total 0 w.1 with
        | inl h => exact Classical.byContradiction fun hne => h1 ⟨h, Ne.symm hne⟩
        | inr h => exact Classical.byContradiction fun hne => h2 ⟨h, hne⟩
      have hd0 : w.1 / w.2 = 0 := by rw [hw10]; grind
      rw [hd0, hT.cAtan_zero]; grind

theorem cComplexArg_neg_imag (hT : RealTransLaws) {w : CComplex} (him : w.2 < 0) :
    cComplexArg w = -(CReal.ofRat (1 / 2) * cPi + cAtan (w.1 / w.2)) := by
  have him' : (0 : CReal) < -w.2 := by grind
  have hpos := cComplexArg_pos_imag hT (w := (w.1, -w.2)) him'
  have hdiv : w.1 / (-w.2) = -(w.1 / w.2) := by grind
  rw [hdiv, hT.cAtan_neg] at hpos
  have hconj : cComplexArg w = -cComplexArg (w.1, -w.2) := by
    unfold cComplexArg; dsimp only
    by_cases h1 : (0 : CReal) < w.1
    · simp only [h1, ↓reduceIte]
      have hd : (-w.2) / w.1 = -(w.2 / w.1) := by grind
      rw [hd, hT.cAtan_neg]; grind
    · simp only [h1, ↓reduceIte]
      by_cases h2 : w.1 < 0
      · have hnle : ¬ (0 : CReal) ≤ w.2 := fun h => him.2 (CReal.le_antisymm him.1 h)
        simp only [h2, hnle, him'.1, ↓reduceIte]
        have hd : (-w.2) / w.1 = -(w.2 / w.1) := by grind
        rw [hd, hT.cAtan_neg]; grind
      · have hnpos : ¬ (0 : CReal) < w.2 := fun h => him.2 (CReal.le_antisymm him.1 h.1)
        simp only [h2, hnpos, him, him', ↓reduceIte]
  rw [hconj, hpos]; grind

theorem cComplexArg_neg_real_zero_imag (hT : RealTransLaws) {a : CReal} (ha : a < 0) :
    cComplexArg (a, 0) = cPi := by
  unfold cComplexArg; dsimp only
  have hnpos : ¬ (0 : CReal) < a := fun h => ha.2 (CReal.le_antisymm ha.1 h.1)
  simp only [hnpos, ha, CReal.le_refl, ↓reduceIte]
  have h0 : (0 : CReal) / a = 0 := by grind
  rw [h0, hT.cAtan_zero]; grind

theorem cComplexArg_bounds (hT : RealTransLaws) (w : CComplex) :
    -cPi ≤ cComplexArg w ∧ cComplexArg w ≤ cPi := by
  have hpi := hT.cPi_nonneg
  have hhalf_nn : (0 : CReal) ≤ CReal.ofRat (1 / 2) := (CReal.ofRat_le_iff 0 (1 / 2)).mpr (by grind)
  have hhalf_le1 : CReal.ofRat (1 / 2) ≤ 1 := (CReal.ofRat_le_iff (1 / 2) 1).mpr (by grind)
  have hhp_nn : 0 ≤ CReal.ofRat (1 / 2) * cPi := CReal.mul_nonneg hhalf_nn hpi
  have hhp_le : CReal.ofRat (1 / 2) * cPi ≤ cPi := by
    have := CReal.mul_le_mul_of_nonneg_right hhalf_le1 hpi; rwa [CReal.one_mul] at this
  unfold cComplexArg
  by_cases h1 : (0 : CReal) < w.1
  · simp only [h1, ↓reduceIte]
    have hlo := cAtan_ge_neg_half_pi hT (w.2 / w.1)
    have hhi := hT.cAtan_le_half_pi (w.2 / w.1)
    constructor <;> grind
  · simp only [h1, ↓reduceIte]
    by_cases h2 : w.1 < 0
    · simp only [h2, ↓reduceIte]
      by_cases h3 : 0 ≤ w.2
      · simp only [h3, ↓reduceIte]
        have hq : w.2 / w.1 ≤ 0 := by
          have hinv : w.1⁻¹ ≤ 0 := by
            have hpos := creal_inv_pos (show (0 : CReal) < -w.1 by grind)
            have hneg : (-w.1)⁻¹ = -w.1⁻¹ := by have hne := h2.2; grind
            rw [hneg] at hpos; grind
          rw [CReal.div_eq_mul_inv]
          have := CReal.mul_le_mul_of_nonneg_left hinv h3; rwa [CReal.mul_zero] at this
        have hlo := cAtan_ge_neg_half_pi hT (w.2 / w.1)
        have hhi := cAtan_nonpos hT hq
        constructor <;> grind
      · simp only [h3, ↓reduceIte]
        have hlt2 : w.2 < 0 := ⟨(CReal.le_total 0 w.2).resolve_left h3,
          fun h0 => h3 (h0 ▸ CReal.le_refl 0)⟩
        have hq : 0 ≤ w.2 / w.1 := by
          have hinv := (creal_inv_pos (show (0 : CReal) < -w.1 by grind)).1
          have hnw2 : 0 ≤ -w.2 := by grind
          have heq : w.2 / w.1 = (-w.2) * (-w.1)⁻¹ := by have hne := h2.2; grind
          rw [heq]; exact CReal.mul_nonneg hnw2 hinv
        have hlo := hT.cAtan_nonneg (w.2 / w.1) hq
        have hhi := hT.cAtan_le_half_pi (w.2 / w.1)
        constructor <;> grind
    · simp only [h2, ↓reduceIte]
      by_cases h3 : (0 : CReal) < w.2
      · simp only [h3, ↓reduceIte]; constructor <;> grind
      · simp only [h3, ↓reduceIte]
        by_cases h4 : w.2 < 0
        · simp only [h4, ↓reduceIte]; constructor <;> grind
        · simp only [h4, ↓reduceIte]; constructor <;> grind

theorem cComplexExp_real_eq (hT : RealTransLaws) (a : CReal) :
    cComplexExp (a, 0) = (cExp a, 0) := by
  unfold cComplexExp; dsimp only
  rw [hT.cCos_zero, hT.cSin_zero]; apply Prod.ext <;> grind

theorem cComplexLog_real_pos_eq (hT : RealTransLaws) {a : CReal} (ha : (0 : CReal) < a) :
    cComplexLog (a, 0) = (cLog a, 0) := by
  unfold cComplexLog cComplexAbs; dsimp only
  have hsq : a * a + (0 : CReal) * 0 = a * a := by grind
  rw [hsq, cSqrt_sq_of_nonneg ha.1, cComplexArg_pos_real_zero_imag hT ha]

theorem cComplexLog_general_eq (hT : RealTransLaws) {w : CComplex} (hw : w ≠ (0, 0)) :
    cComplexLog w = (CReal.ofRat (1 / 2) * cLog (w.1 * w.1 + w.2 * w.2), cComplexArg w) := by
  unfold cComplexLog cComplexAbs
  rw [hT.cLog_cSqrt (w.1 * w.1 + w.2 * w.2) (cComplex_normSq_pos hw)]

theorem cExp_ne_zero (hT : RealTransLaws) (x : CReal) : cExp x ≠ 0 := fun h0 => by
  have h := hT.cExp_mul_neg x
  rw [h0, CReal.zero_mul] at h
  exact CReal.one_ne_zero h.symm

theorem cExp_inv_eq_neg (hT : RealTransLaws) (x : CReal) : 1 / cExp x = cExp (-x) := by
  have hne := cExp_ne_zero hT x
  have h := hT.cExp_mul_neg x
  grind

theorem cComplexSin_real_eq (hT : RealTransLaws) (a : CReal) :
    cComplexSin (a, 0) = (cSin a, 0) := by
  unfold cComplexSin; dsimp only
  rw [show -(0 : CReal) = 0 by grind, hT.cExp_zero]
  apply Prod.ext <;> grind

theorem cComplexSin_general_eq (hT : RealTransLaws) (w : CComplex) :
    cComplexSin w =
      (cSin w.1 * (CReal.ofRat (1 / 2) * (cExp w.2 + 1 / cExp w.2)),
       cCos w.1 * (CReal.ofRat (1 / 2) * (cExp w.2 - 1 / cExp w.2))) := by
  unfold cComplexSin; rw [cExp_inv_eq_neg hT w.2]

theorem cComplexCos_real_eq (hT : RealTransLaws) (a : CReal) :
    cComplexCos (a, 0) = (cCos a, 0) := by
  unfold cComplexCos; dsimp only
  rw [show -(0 : CReal) = 0 by grind, hT.cExp_zero]
  apply Prod.ext <;> grind

theorem cComplexCos_general_eq (hT : RealTransLaws) (w : CComplex) :
    cComplexCos w =
      (cCos w.1 * (CReal.ofRat (1 / 2) * (cExp w.2 + 1 / cExp w.2)),
       -(cSin w.1 * (CReal.ofRat (1 / 2) * (cExp w.2 - 1 / cExp w.2)))) := by
  unfold cComplexCos; rw [cExp_inv_eq_neg hT w.2]

theorem cComplexAtan_real_eq (hT : RealTransLaws) (a : CReal) :
    cComplexAtan (a, 0) = (cAtan a, 0) := by
  unfold cComplexAtan cComplexLog cComplexAbs
  dsimp only
  have hdiv : cComplexDiv (CComplex.cAdd (1, 0) (-0, a)) (CComplex.cSub (1, 0) (-0, a)) =
      ((1 - a * a) / (1 + a * a), (CReal.ofRat 2 * a) / (1 + a * a)) := by
    rw [cComplexDiv_general_eq]
    dsimp only [CComplex.cAdd, CComplex.cSub]
    have hden : (1 : CReal) + a * a ≠ 0 := by
      have ha2 := CReal.sq_nonneg a; have h1 := CReal.zero_lt_one; grind
    apply Prod.ext <;> dsimp only <;> grind
  rw [hdiv]
  have hnorm : ((1 - a * a) / (1 + a * a)) * ((1 - a * a) / (1 + a * a)) +
      ((CReal.ofRat 2 * a) / (1 + a * a)) * ((CReal.ofRat 2 * a) / (1 + a * a)) = 1 := by
    have hden : (1 : CReal) + a * a ≠ 0 := by
      have ha2 := CReal.sq_nonneg a; have h1 := CReal.zero_lt_one; grind
    grind
  dsimp only
  rw [hnorm, cSqrt_one, hT.cLog_one, hT.cAtan_double_arg]
  apply Prod.ext <;> grind

theorem cComplexAtan_domain_valid {w : CComplex} (h1 : w ≠ (0, 1)) (h2 : w ≠ (0, -1)) :
    let iz : CComplex := (-w.2, w.1)
    let num : CComplex := CComplex.cAdd (1, 0) iz
    let den : CComplex := CComplex.cSub (1, 0) iz
    den ≠ (0, 0) ∧ cComplexDiv num den ≠ (0, 0) := by
  dsimp only
  have hden : CComplex.cSub (1, 0) (-w.2, w.1) ≠ (0, 0) := fun heq => by
    have ha := congrArg Prod.fst heq; have hb := congrArg Prod.snd heq
    dsimp only [CComplex.cSub] at ha hb
    exact h2 (Prod.ext (by grind) (by grind))
  have hnum : CComplex.cAdd (1, 0) (-w.2, w.1) ≠ (0, 0) := fun heq => by
    have ha := congrArg Prod.fst heq; have hb := congrArg Prod.snd heq
    dsimp only [CComplex.cAdd] at ha hb
    exact h1 (Prod.ext (by grind) (by grind))
  refine ⟨hden, fun hq => ?_⟩
  have hdiv : cComplexDiv (CComplex.cAdd (1, 0) (-w.2, w.1)) (CComplex.cSub (1, 0) (-w.2, w.1)) =
      CComplex.cDiv (CComplex.cAdd (1, 0) (-w.2, w.1)) (CComplex.cSub (1, 0) (-w.2, w.1)) := by
    unfold cComplexDiv cComplexInv CComplex.cDiv CComplex.cInv CComplex.normSq
    simp only [CReal.div_eq_mul_inv]
  rw [hdiv] at hq
  have hm := congrArg (fun z => CComplex.cMul z (CComplex.cSub (1, 0) (-w.2, w.1))) hq
  change CComplex.cMul _ _ = CComplex.cMul CComplex.zero _ at hm
  rw [CComplex.zero_cMul] at hm
  have hcancel : CComplex.cMul (CComplex.cDiv (CComplex.cAdd (1, 0) (-w.2, w.1))
      (CComplex.cSub (1, 0) (-w.2, w.1))) (CComplex.cSub (1, 0) (-w.2, w.1)) =
      CComplex.cAdd (1, 0) (-w.2, w.1) := by
    unfold CComplex.cDiv
    rw [CComplex.cMul_assoc, CComplex.cInv_cMul_cancel hden, CComplex.cMul_one]
  rw [hcancel] at hm
  exact hnum hm

theorem cComplexAtanh_real_eq (hT : RealTransLaws) {a : CReal}
    (hlo : -(1 : CReal) < a) (hhi : a < 1) :
    cComplexAtanh (a, 0) = (cAtanh a, 0) := by
  unfold cComplexAtanh cComplexLog cComplexAbs
  dsimp only
  have h1ma : (0 : CReal) < 1 - a := by grind
  have h1pa : (0 : CReal) < 1 + a := by grind
  have hq : cComplexDiv (CComplex.cAdd (1, 0) (a, 0)) (CComplex.cSub (1, 0) (a, 0)) =
      ((1 + a) / (1 - a), 0) := by
    dsimp only [CComplex.cAdd, CComplex.cSub]
    rw [show (0 : CReal) + 0 = 0 by grind, show (0 : CReal) - 0 = 0 by grind,
      cComplexDiv_real_eq h1ma.2.symm]
    refine Prod.ext rfl ?_; dsimp only; grind
  have hqPos : (0 : CReal) < (1 + a) / (1 - a) := creal_div_pos h1pa h1ma
  rw [hq]; dsimp only
  have hsq : ((1 + a) / (1 - a)) * ((1 + a) / (1 - a)) + (0 : CReal) * 0 =
      ((1 + a) / (1 - a)) * ((1 + a) / (1 - a)) := by grind
  rw [hsq, cSqrt_sq_of_nonneg hqPos.1, cComplexArg_pos_real_zero_imag hT hqPos,
    hT.cAtanh_eq_half_log a hlo hhi]
  refine Prod.ext rfl ?_; grind

theorem cComplexAtanh_domain_valid {w : CComplex} (h1 : w ≠ (1, 0)) (h2 : w ≠ (-1, 0)) :
    let num : CComplex := CComplex.cAdd (1, 0) w
    let den : CComplex := CComplex.cSub (1, 0) w
    den ≠ (0, 0) ∧ cComplexDiv num den ≠ (0, 0) := by
  dsimp only
  have hden : CComplex.cSub (1, 0) w ≠ (0, 0) := fun heq => by
    have ha := congrArg Prod.fst heq; have hb := congrArg Prod.snd heq
    dsimp only [CComplex.cSub] at ha hb
    exact h1 (Prod.ext (by grind) (by grind))
  have hnum : CComplex.cAdd (1, 0) w ≠ (0, 0) := fun heq => by
    have ha := congrArg Prod.fst heq; have hb := congrArg Prod.snd heq
    dsimp only [CComplex.cAdd] at ha hb
    exact h2 (Prod.ext (by grind) (by grind))
  refine ⟨hden, fun hq => ?_⟩
  have hdiv : cComplexDiv (CComplex.cAdd (1, 0) w) (CComplex.cSub (1, 0) w) =
      CComplex.cDiv (CComplex.cAdd (1, 0) w) (CComplex.cSub (1, 0) w) := by
    unfold cComplexDiv cComplexInv CComplex.cDiv CComplex.cInv CComplex.normSq
    simp only [CReal.div_eq_mul_inv]
  rw [hdiv] at hq
  have hm := congrArg (fun z => CComplex.cMul z (CComplex.cSub (1, 0) w)) hq
  change CComplex.cMul _ _ = CComplex.cMul CComplex.zero _ at hm
  rw [CComplex.zero_cMul] at hm
  have hcancel : CComplex.cMul (CComplex.cDiv (CComplex.cAdd (1, 0) w) (CComplex.cSub (1, 0) w))
      (CComplex.cSub (1, 0) w) = CComplex.cAdd (1, 0) w := by
    unfold CComplex.cDiv
    rw [CComplex.cMul_assoc, CComplex.cInv_cMul_cancel hden, CComplex.cMul_one]
  rw [hcancel] at hm
  exact hnum hm

end

end LeanQbe.T.Examples.Flint.Proofs
