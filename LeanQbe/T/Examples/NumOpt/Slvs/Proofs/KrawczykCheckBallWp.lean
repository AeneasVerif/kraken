/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckSpecs
import LeanQbe.T.Examples.NumOpt.Slvs.Proofs.KrawczykCheckBallMath
import LeanQbe.T.Examples.BRep.Proofs.Tier0Math
import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Omega
meta import LeanQbe.T.Native.Std3Guard

/-!
# `NumOpt.Slvs.Proofs.KrawczykCheckBallWp`: FrameCalc V2.8 WPs for 8 New Pure-GPR Ball Primitives

Proves all `8` extended pure-GPR `SlvsBall` functions (`slvs_ball_nonneg`, `slvs_ball_from_f64_rad`,
`slvs_ball_abs_hi`, `slvs_div_pow2_ceil`, `slvs_ball_inv`, `slvs_isqrt_shl`, `slvs_ball_sqrt`,
`slvs_ball_abs_hi_f64_bits`) with 100% FrameCalc V2.8 (`fsteps`, `fperm`, `floop_inv`, zero
`bv_omega`, zero `sep_ac`, `<= std3`, `0 sorry`).
(The `9` reused `BRep.Src.Tier0` `brep_fb64_*` WPs live in `KrawczykCheckBallReuseWp.lean`.)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BallWp

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Spec
open LeanQbe.T.Examples.NumOpt.Slvs.Src.KrawczykCheck
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs
open LeanQbe.T.Examples.NumOpt.Slvs.Proofs.Specs
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private BitVec & Separation Helpers for Extended `SlvsBall` Primitives -/

private theorem slvs_fb64Slot_store {p : BitVec 64} (w : Fb64Word) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Fb64Slot p ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p w.mid_m) i32 (p + 8#64) ∧
    storeOk (storeMem (storeMem m i64 p w.mid_m) i32 (p + 8#64) w.rad_m) i32 (p + 12#64) ∧
    (Fb64WordAt p w ⋆ R)
      (storeMem (storeMem (storeMem m i64 p w.mid_m) i32 (p + 8#64) w.rad_m)
        i32 (p + 12#64) w.exp) := by
  obtain ⟨m1, m2, hu, hd, ⟨m0, r0, e0, hm1⟩, hm2⟩ := sep_iff.mp hm
  have h0 : ((cell64 p m0 ⋆ cell (t := i32) (p + 8#64) r0 ⋆
      cell (t := i32) (p + 12#64) e0) ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  have hf0 : (cell64 p m0 ⋆ (cell (t := i32) (p + 8#64) r0 ⋆
      cell (t := i32) (p + 12#64) e0 ⋆ R)) m := by fperm h0
  obtain ⟨hok0, hm1'⟩ := store_cell64 w.mid_m hf0
  have hf1 : (cell (t := i32) (p + 8#64) r0 ⋆
      (cell64 p w.mid_m ⋆ cell (t := i32) (p + 12#64) e0 ⋆ R))
      (storeMem m i64 p w.mid_m) := by fperm hm1'
  obtain ⟨hok1, hm2'⟩ := store_cell (t := i32) w.rad_m (by decide) hf1
  have hf2 : (cell (t := i32) (p + 12#64) e0 ⋆
      (cell64 p w.mid_m ⋆ cell (t := i32) (p + 8#64) w.rad_m ⋆ R))
      (storeMem (storeMem m i64 p w.mid_m) i32 (p + 8#64) w.rad_m) := by fperm hm2'
  obtain ⟨hok2, hm3'⟩ := store_cell (t := i32) w.exp (by decide) hf2
  refine ⟨hok0, hok1, hok2, ?_⟩
  unfold Fb64WordAt; fperm hm3'

private theorem slvs_bv32_setWidth64_toInt (r : BitVec 32) :
    (r.setWidth 64).toInt = Int.ofNat r.toNat ∧ (r.setWidth 64).toNat = r.toNat := by
  have hr := r.isLt
  have h232 : (2 ^ 32 : Nat) = 4294967296 := by decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hN : (r.setWidth 64).toNat = r.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have hI : (r.setWidth 64).toInt = Int.ofNat r.toNat := by
    have h := BitVec.toInt_eq_toNat_cond (r.setWidth 64)
    have hlt : 2 * (r.setWidth 64).toNat < 2 ^ 64 := by omega
    simp only [hlt, ↓reduceIte] at h
    simpa [hN, Int.ofNat_eq_natCast] using h
  exact ⟨hI, hN⟩

private theorem slvs_bv64_abs_toNat (x : BitVec 64) (_hx : x.toInt.natAbs < 2 ^ 63) :
    (if x.toInt < 0 then 0#64 - x else x).toNat = x.toInt.natAbs := by
  have h263 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hxt := BitVec.toInt_eq_toNat_cond x
  have hlt := x.isLt
  by_cases hneg : x.toInt < 0
  · rw [ite_eq_left hneg, BitVec.zero_sub, BitVec.toNat_neg]
    have hpos : 0 < x.toNat := by split at hxt <;> omega
    rw [Nat.mod_eq_of_lt (by omega)]; split at hxt <;> omega
  · rw [ite_eq_right hneg]; split at hxt <;> omega

private theorem slvs_bv64_clz_props {x : BitVec 64} (hne : x ≠ 0#64) :
    let k := 63 - x.clz.toNat
    x.clz.toNat ≤ 63 ∧ 2 ^ k ≤ x.toNat ∧ x.toNat < 2 ^ (k + 1) := by
  have hxpos : x.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
  have hclz : x.clz.toNat = 64 - (x.toNat.log2 + 1) := by
    rw [BitVec.toNat_clz]; simp [hne]
  have hlg : x.toNat.log2 < 64 := (Nat.log2_lt hxpos).mpr x.isLt
  have hkEq : 63 - x.clz.toNat = x.toNat.log2 := by omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [hkEq]; exact (Nat.le_log2 hxpos).mp (Nat.le_refl _)
  · rw [hkEq]; exact (Nat.log2_lt hxpos).mp (Nat.lt_succ_self _)

private theorem slvs_bv64_pow2_sub1_mask {s : BitVec 64} (hs : s.toNat < 64) :
    ((1#64 <<< s) - 1#64).toNat = 2 ^ s.toNat - 1 := by
  have hpow : 2 ^ s.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hs
  have hpos : 0 < 2 ^ s.toNat := Nat.two_pow_pos s.toNat
  have hsh : (1#64 <<< s).toNat = 2 ^ s.toNat := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpow]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hsh]; show 1 ≤ 2 ^ s.toNat; omega), hsh]; rfl

private theorem slvs_bv64_and_mask_toNat (x : BitVec 64) {s : BitVec 64} (hs : s.toNat < 64) :
    (x &&& ((1#64 <<< s) - 1#64)).toNat = x.toNat % 2 ^ s.toNat := by
  rw [BitVec.toNat_and, slvs_bv64_pow2_sub1_mask hs, Nat.and_two_pow_sub_one_eq_mod]

private theorem slvs_bv64_ushr_toNat (x s : BitVec 64) :
    (x >>> s).toNat = x.toNat / 2 ^ s.toNat := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem slvs_umul128_eq (a b : BitVec 64) :
    (BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)).toNat * 2 ^ 64 + (a * b).toNat =
      a.toNat * b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  have hhi : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 :=
    Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha hb)
  rw [BitVec.toNat_ofNat, BitVec.toNat_mul, Nat.mod_eq_of_lt hhi]
  exact Nat.div_add_mod' (a.toNat * b.toNat) (2 ^ 64)

private theorem slvs_u128_le_iff {ah al bh bl : BitVec 64} :
    (ah.toNat < bh.toNat ∨ (ah = bh ∧ al.toNat ≤ bl.toNat)) ↔
      ah.toNat * 2 ^ 64 + al.toNat ≤ bh.toNat * 2 ^ 64 + bl.toNat := by
  have hal := al.isLt; have hbl := bl.isLt
  constructor
  · rintro (hlt | ⟨rfl, hle⟩)
    · have : (ah.toNat + 1) * 2 ^ 64 ≤ bh.toNat * 2 ^ 64 :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · omega
  · intro hle
    by_cases hlt : ah.toNat < bh.toNat
    · exact Or.inl hlt
    · by_cases heq : ah.toNat = bh.toNat
      · exact Or.inr ⟨BitVec.eq_of_toNat_eq heq, by rw [heq] at hle; omega⟩
      · exfalso
        have : (bh.toNat + 1) * 2 ^ 64 ≤ ah.toNat * 2 ^ 64 :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega

private theorem wp_join1_pure_ball {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t]] → Blocks Val Cont rs [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (v : Val t)
    (hbody : ∀ J : Cont [t], wp Γ Q X (Blocks.get (bodies (J, ())) .here (v, ())) m)
    (hentry : ∀ J : Cont [t], J (v, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) bodies entry) m :=
  wp_join_state_pure (α := Unit) (proj := fun _ => (v, ())) (Inv := fun _ => True)
    (fun J _ _ => hbody J) (fun J hJ => hentry J (hJ () trivial))

private theorem wp_join2_pure_ball {Γ : Env} {rs : List Ty} {t1 t2 : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t1, t2]] → Blocks Val Cont rs [[t1, t2]]}
    {entry : Tup Cont [[t1, t2]] → Expr Val Cont rs} (v1 : Val t1) (v2 : Val t2)
    (hbody : ∀ J : Cont [t1, t2], wp Γ Q X (Blocks.get (bodies (J, ())) .here (v1, v2, ())) m)
    (hentry : ∀ J : Cont [t1, t2], J (v1, v2, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t1, t2]]) bodies entry) m :=
  wp_join_state_pure (α := Unit) (proj := fun _ => (v1, v2, ())) (Inv := fun _ => True)
    (fun J _ _ => hbody J) (fun J hJ => hentry J (hJ () trivial))

private theorem indet_of_encloses_all {w : Fb64Word} (henc : ∀ x : CReal, w.Encloses x) :
    w.rad_m = fb64IndetRad := by
  by_cases hi : w.rad_m = fb64IndetRad
  · exact hi
  · exfalso
    let hiR := dyadicVal (w.mid_m.toInt + Int.ofNat w.rad_m.toNat) w.exp.toInt
    have hbad := (henc (CReal.ofRat (hiR + 1))).resolve_left hi
    have hle := (CReal.ofRat_le_iff _ _).mp hbad.2; grind

/-! ## 3. `slvs_ball_nonneg_wp` (fn 10) -/

public theorem slvs_ball_nonneg_wp (Γ : Env) :
    ∀ xs m Q X, slvsBallNonnegSpec xs m Q X → Func.wp Γ slvs_ball_nonneg.body xs m Q X := by
  dsimp [slvs_ball_nonneg]
  rintro ⟨aPtr, ⟨⟩⟩ m Q X ⟨wa, R, ⟨hldM, hldR, _, _⟩, _, hQ⟩
  unfold Func.wp slvs_ball_nonneg_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨_, hldR, ?_⟩
      sym =>
        fsteps_nogrp
        · tactic => exact Or.inl rfl
        · tactic => intro h; exact absurd h (by decide)
        · ftactic =>
            have hfin : wa.rad_m ≠ fb64IndetRad := hc
            obtain ⟨hrI, _⟩ := slvs_bv32_setWidth64_toInt wa.rad_m
            refine ⟨_, hldM, ?_⟩
            sym =>
              fsteps
              · tactic => exact Or.inr rfl
              · tactic =>
                  intro _
                  have hge : Int.ofNat wa.rad_m.toNat ≤ wa.mid_m.toInt := by
                    have h := BitVec.sle_iff_toInt_le.mp hc
                    rwa [hrI] at h
                  refine ⟨hfin, slvs_dyadicVal_nonneg (by omega) _,
                    fun x hx => slvs_ball_nonneg_sound hfin hge hx⟩
              · tactic => exact Or.inl rfl
              · tactic => intro h; exact absurd h (by decide)

/-! ## 4. `slvs_ball_from_f64_rad_wp` (fn 11) -/

public theorem slvs_ball_from_f64_rad_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, slvsBallFromF64RadSpec xs m Q X →
      Func.wp Γ slvs_ball_from_f64_rad.body xs m Q X := by
  dsimp [slvs_ball_from_f64_rad]
  rintro ⟨resPtr, bits, ⟨⟩⟩ m Q X ⟨R, hmSlot, hQ⟩
  unfold Func.wp slvs_ball_from_f64_rad_body
  have hBexp : (bits >>> 52 &&& 2047).toNat = f64ExpBits bits := rfl
  have hFrac : (bits &&& 4503599627370495).toNat = f64FracBits bits := rfl
  sym =>
    fsteps
    · ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hIndet _ m _ X ⟨R, hmSlot, fun w m' hwf henc hm' =>
          hQ w m' hwf (fun _ x _ _ => henc x) hm'⟩
    · ftactic =>
        let w0 : Fb64Word := ⟨0#64, 0#32, 0#32⟩
        have hWf0 : w0.Wf := Or.inr ⟨by decide, by decide, by decide⟩
        obtain ⟨hok0, hok1, hok2, hm'⟩ := slvs_fb64Slot_store w0 hmSlot
        refine ⟨hok0, hok1, hok2, hQ w0 _ hWf0 (fun _ x hlo hhi => ?_) hm'⟩
        have he0 : f64ExpBits bits = 0 := by
          rw [← hBexp, show (bits >>> 52 &&& 2047) = 0 from by assumption]; rfl
        have hf0 : f64FracBits bits = 0 := by
          rw [← hFrac, show (bits &&& 4503599627370495) = 0 from by assumption]; rfl
        have hrat0 : f64BitsToRat bits = 0 := by
          unfold f64BitsToRat; rw [he0, hf0]
          have hd : dyadicVal 0 (-1074) = 0 := dyadicVal_zero (-1074)
          change (if f64SignBit bits then -dyadicVal 0 (-1074) else dyadicVal 0 (-1074)) = 0
          rw [hd]; split <;> decide
        rw [hrat0] at hlo hhi
        have hd0 : dyadicVal (0 - Int.ofNat 0) 0 = 0 := dyadicVal_zero 0
        have hd1 : dyadicVal (0 + Int.ofNat 0) 0 = 0 := dyadicVal_zero 0
        have hneg0 : (-0 : Rat) = 0 := rfl
        rw [hneg0] at hlo
        exact Or.inr ⟨
          by change CReal.ofRat (dyadicVal (0 - Int.ofNat 0) 0) ≤ x; rw [hd0]; exact hlo,
          by change x ≤ CReal.ofRat (dyadicVal (0 + Int.ofNat 0) 0); rw [hd1]; exact hhi⟩
    · ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hIndet _ m _ X ⟨R, hmSlot, fun w m' hwf henc hm' =>
          hQ w m' hwf (fun _ x _ _ => henc x) hm'⟩
    · ftactic =>
        have he0 : f64ExpBits bits = 0 := by
          rw [← hBexp, show (bits >>> 52 &&& 2047) = 0 from by assumption]; rfl
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        have hexp : (BitVec.signExtend 64 (-1074 : BitVec 32)).toInt = -1074 := by decide
        refine hPack _ m _ X ⟨R, by rw [hexp]; decide, hmSlot, fun w m' hwf henc hm' =>
          hQ w m' hwf (fun _ x hlo hhi => ?_) hm'⟩
        have hsign : f64SignBit bits = false := by
          unfold f64SignBit; rw [show bits >>> 63 = 0 from by assumption]; rfl
        have hrat : f64BitsToRat bits = dyadicVal (Int.ofNat (f64FracBits bits)) (-1074) := by
          unfold f64BitsToRat; dsimp only; rw [hsign, he0]; simp
        rw [hrat] at hlo hhi
        have hbr := slvs_ball_from_f64_rad_bracket hlo hhi
        refine henc x ?_ ?_
        · rw [hexp, ite_eq_right (by decide), show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
            show Int.ofNat 0 = 0 from rfl, hFrac]
          exact hbr.1
        · rw [hexp, ite_eq_right (by decide), show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
            show Int.ofNat 0 = 0 from rfl, hFrac]
          exact hbr.2
    · ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        refine hIndet _ m _ X ⟨R, hmSlot, fun w m' hwf henc hm' =>
          hQ w m' hwf (fun _ x _ _ => henc x) hm'⟩
    · ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]
        have heLt : f64ExpBits bits < 2047 := by
          have hlt := Nat.mod_lt (bits.toNat / 2 ^ 52) (by decide : 0 < 2 ^ 11)
          have heNe : f64ExpBits bits ≠ 2047 := fun h =>
            (by assumption : (bits >>> 52 &&& 2047) ≠ 2047)
              (BitVec.eq_of_toNat_eq (by rw [hBexp, h]; rfl))
          unfold f64ExpBits at heNe ⊢
          rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
            show (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 by decide,
            Nat.and_two_pow_sub_one_eq_mod] at heNe ⊢
          omega
        have hePos : 0 < f64ExpBits bits := by
          have heNe : f64ExpBits bits ≠ 0 := fun h =>
            (by assumption : (bits >>> 52 &&& 2047) ≠ 0)
              (BitVec.eq_of_toNat_eq (by rw [hBexp, h]; rfl))
          omega
        have h264 : (2 ^ 64 : Int) = 18446744073709551616 := by decide
        have hExpInt : ((bits >>> 52 &&& 2047) - 1075#64).toInt =
            Int.ofNat (f64ExpBits bits) - 1075 := by
          have hbeI : (bits >>> 52 &&& 2047).toInt = Int.ofNat (f64ExpBits bits) := by
            have h := BitVec.toInt_eq_toNat_cond (bits >>> 52 &&& 2047)
            rw [hBexp] at h
            simp only [show 2 * f64ExpBits bits < 2 ^ 64 by omega, ↓reduceIte] at h
            simpa [Int.ofNat_eq_natCast] using h
          rw [BitVec.toInt_sub, hbeI, show (1075#64 : BitVec 64).toInt = 1075 from rfl]
          simp only [Int.ofNat_eq_natCast]
          rw [Int.bmod_eq_of_le (by omega) (by omega)]
        have hRadN : (4503599627370496 ||| (bits &&& 4503599627370495)).toNat =
            (1 <<< 52) + f64FracBits bits := by
          have hflt : f64FracBits bits < 2 ^ 52 := by
            unfold f64FracBits
            rw [BitVec.toNat_and,
              show (0xFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 52 - 1 by decide,
              Nat.and_two_pow_sub_one_eq_mod]
            exact Nat.mod_lt _ (Nat.two_pow_pos 52)
          rw [BitVec.toNat_or, hFrac,
            show (4503599627370496 : BitVec 64).toNat = 2 ^ 52 by decide,
            show (1 <<< 52 : Nat) = 2 ^ 52 by decide]
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_or, Nat.testBit_two_pow]
          by_cases hi : i < 52
          · have hne : decide (52 = i) = false := by simp; omega
            rw [hne, Bool.false_or, Nat.testBit_two_pow_add_gt hi]
          · by_cases h52 : i = 52
            · subst h52
              simp only [decide_true, Bool.true_or, Nat.testBit, Nat.shiftRight_eq_div_pow]
              have hdiv : (2 ^ 52 + f64FracBits bits) / 2 ^ 52 = 1 := by
                have := Nat.add_div_left (f64FracBits bits) (Nat.two_pow_pos 52)
                rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos 52),
                  Nat.div_eq_of_lt hflt]
              rw [hdiv]; decide
            · have hne : decide (52 = i) = false := by simp; omega
              rw [hne, Bool.false_or]
              have hp : 2 ^ 53 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
              have h253 : 2 ^ 52 + 2 ^ 52 = 2 ^ 53 := by decide
              rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
        refine hPack _ m _ X ⟨R, by rw [hExpInt]; simp only [Int.ofNat_eq_natCast]; omega, hmSlot,
          fun w m' hwf henc hm' => hQ w m' hwf (fun _ x hlo hhi => ?_) hm'⟩
        have hsign : f64SignBit bits = false := by
          unfold f64SignBit; rw [show bits >>> 63 = 0 from by assumption]; rfl
        have hne : (f64ExpBits bits == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        have hrat : f64BitsToRat bits =
            dyadicVal (Int.ofNat ((1 <<< 52) + f64FracBits bits))
              (Int.ofNat (f64ExpBits bits) - 1075) := by
          unfold f64BitsToRat; dsimp only; rw [hsign, hne]; simp
        rw [hrat] at hlo hhi
        have hbr := slvs_ball_from_f64_rad_bracket hlo hhi
        refine henc x ?_ ?_
        · rw [hExpInt, ite_eq_right (by decide), show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
            show Int.ofNat 0 = 0 from rfl, hRadN]
          exact hbr.1
        · rw [hExpInt, ite_eq_right (by decide), show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
            show Int.ofNat 0 = 0 from rfl, hRadN]
          exact hbr.2

/-! ## 5. `slvs_ball_abs_hi_wp` (fn 12) -/

public theorem slvs_ball_abs_hi_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec) :
    ∀ xs m Q X, slvsBallAbsHiSpec xs m Q X → Func.wp Γ slvs_ball_abs_hi.body xs m Q X := by
  dsimp [slvs_ball_abs_hi]
  rintro ⟨resPtr, aPtr, ⟨⟩⟩ m Q X ⟨wa, R, ⟨hldM, hldR, hldE, hWfA⟩, hmSlot, hQ⟩
  unfold Func.wp slvs_ball_abs_hi_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨_, hldM, ?_⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          refine ⟨_, hldR, ?_⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              refine ⟨_, hldE, ?_⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine hIndet _ m _ X ⟨R, hmSlot, fun w m' hwf henc hm' =>
                      hQ w m' hwf (fun _ => indet_of_encloses_all henc)
                        (fun hne => absurd hc hne) hm'⟩
                · ftactic =>
                    have hfin : wa.rad_m ≠ fb64IndetRad := hc
                    have hwfF := hWfA.resolve_left hfin
                    have hmaxMid : wa.mid_m.toInt.natAbs < 2 ^ 60 := by
                      have h := hwfF.1; unfold fb64MaxMid at h
                      have h1 : ((1 <<< 60 : Int) - 1) = 2 ^ 60 - 1 := by decide
                      rw [h1] at h; simp only [Int.ofNat_eq_natCast] at h; omega
                    have hmaxRad : wa.rad_m.toNat < 2 ^ 30 := by
                      have h := hwfF.2.1; unfold fb64MaxRad at h; omega
                    have hmaxExp : wa.exp.toInt.natAbs ≤ 2 ^ 29 := by
                      have h := hwfF.2.2; unfold fb64MaxExp at h
                      have h1 : (1 <<< 29 : Int) = 2 ^ 29 := by decide
                      rw [h1] at h; simp only [Int.ofNat_eq_natCast] at h; omega
                    have hsext : (wa.exp.signExtend 64).toInt = wa.exp.toInt :=
                      BitVec.toInt_signExtend_of_le (by decide)
                    have h263 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
                    have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
                    let amBV := if wa.mid_m.toInt < 0 then 0#64 - wa.mid_m else wa.mid_m
                    have habsN : amBV.toNat = wa.mid_m.toInt.natAbs :=
                      slvs_bv64_abs_toNat wa.mid_m (by omega)
                    have hrN : (wa.rad_m.setWidth 64).toNat = wa.rad_m.toNat :=
                      (slvs_bv32_setWidth64_toInt wa.rad_m).2
                    have huN : (amBV + wa.rad_m.setWidth 64).toNat =
                        wa.mid_m.toInt.natAbs + wa.rad_m.toNat := by
                      rw [BitVec.toNat_add, habsN, hrN, Nat.mod_eq_of_lt (by omega)]
                    refine wp_join1_pure_ball amBV ?_ (fun J hJ => ?_)
                    · intro _
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                          refine hPack _ m _ X ⟨R,
                            by rw [hsext]; simp only [Int.ofNat_eq_natCast]; omega, hmSlot,
                            fun w m' hwf henc hm' =>
                              hQ w m' hwf (fun h => absurd h hfin) (fun _ => ?_) hm'⟩
                          have ⟨hU0, hUbds⟩ := slvs_ball_abs_hi_bounds hfin
                          refine ⟨hU0, ?_, hUbds, ?_⟩
                          · unfold KrawIv.absMax fb64ToKrawIv
                            have h1 := hUbds _ (fb64_encloses_endpoints wa).1
                            have h2 := hUbds _ (fb64_encloses_endpoints wa).2
                            have h1r := (CReal.ofRat_le_iff _ _).mp h1.1
                            have h1u := (CReal.ofRat_le_iff _ _).mp h1.2
                            have h2r := (CReal.ofRat_le_iff _ _).mp h2.1
                            have h2u := (CReal.ofRat_le_iff _ _).mp h2.2
                            unfold Rat.abs; split <;> split <;> grind
                          · refine henc _ ?_ ?_
                            · rw [hsext, ite_eq_right (by decide),
                                show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
                                show Int.ofNat 0 = 0 from rfl, Int.sub_zero, huN]
                              exact CReal.le_refl _
                            · rw [hsext, ite_eq_right (by decide),
                                show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
                                show Int.ofNat 0 = 0 from rfl, Int.add_zero, huN]
                              exact CReal.le_refl _
                    · sym =>
                        fsteps
                        · tactic =>
                            have hneg : wa.mid_m.toInt < 0 :=
                              BitVec.slt_iff_toInt_lt.mp (by assumption)
                            have heq : 0#64 - wa.mid_m = amBV := (ite_eq_left hneg).symm
                            simpa [heq] using hJ
                        · tactic =>
                            have hnn : ¬(wa.mid_m.toInt < 0) := fun h =>
                              Bool.false_ne_true
                                ((by assumption : wa.mid_m.slt 0#64 = false).symm.trans
                                  (BitVec.slt_iff_toInt_lt.mpr h))
                            have heq : wa.mid_m = amBV := (ite_eq_right hnn).symm
                            simpa [heq] using hJ

/-! ## 6. `slvs_div_pow2_ceil_wp` & `slvs_ball_inv_wp` (fns 13–14) -/

public theorem slvs_div_pow2_ceil_wp (Γ : Env) :
    ∀ xs m Q X, slvsDivPow2CeilSpec xs m Q X → Func.wp Γ slvs_div_pow2_ceil.body xs m Q X := by
  dsimp [slvs_div_pow2_ceil]
  rintro ⟨k, d, roundUp, ⟨⟩⟩ m Q X ⟨hkLe, hdGe, hdLt, hQ⟩
  unfold Func.wp slvs_div_pow2_ceil_body
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h261 : (2 ^ 61 : Nat) = 2305843009213693952 := by decide
  have hpowK : (1#64 <<< (k.toNat % 64)).toNat = 2 ^ k.toNat := by
    have hlt64 : 2 ^ k.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    rw [Nat.mod_eq_of_lt (by omega), BitVec.toNat_shiftLeft,
      show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt hlt64]
  have hdPos : 0 < d.toNat := Nat.lt_of_lt_of_le (Nat.two_pow_pos k.toNat) hdGe
  let initRem : BitVec 64 := if d ≤ 1#64 <<< (k.toNat % 64) then (1#64 <<< (k.toNat % 64)) - d
    else 1#64 <<< (k.toNat % 64)
  let initQ : BitVec 64 := if d ≤ 1#64 <<< (k.toNat % 64) then 1#64 else 0#64
  have hInit : initRem.toNat < d.toNat ∧ initQ.toNat ≤ 1 ∧
      initQ.toNat * d.toNat + initRem.toNat = 2 ^ k.toNat := by
    dsimp only [initRem, initQ]
    by_cases hge : d ≤ 1#64 <<< (k.toNat % 64)
    · rw [ite_eq_left hge, ite_eq_left hge]
      have hgeN : d.toNat ≤ 2 ^ k.toNat := by have := BitVec.le_def.mp hge; rwa [hpowK] at this
      have hsub : ((1#64 <<< (k.toNat % 64)) - d).toNat = 2 ^ k.toNat - d.toNat := by
        rw [BitVec.toNat_sub_of_le hge, hpowK]
      rw [hsub, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
    · rw [ite_eq_right hge, ite_eq_right hge, hpowK, show (0#64 : BitVec 64).toNat = 0 from rfl]
      have hltN : 2 ^ k.toNat < d.toNat := by
        rw [BitVec.le_def, hpowK] at hge; omega
      omega
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join2_pure_ball initQ initRem ?_ (fun J0 hJ0 => ?_)
      · intro _
        sym =>
          fsteps_nogrp
          ftactic =>
            floop_inv
              (inv := fun (q, rem, t, ()) ml =>
                ml = m ∧ t.toNat ≤ 56 ∧ rem.toNat < d.toNat ∧
                q.toNat ≤ 2 ^ t.toNat ∧
                q.toNat * d.toNat + rem.toNat = 2 ^ (k.toNat + t.toNat))
              (μ := fun (_, _, t, ()) => 56 - t.toNat)
            · fjump
              exact ⟨rfl, Nat.zero_le 56, hInit.1, hInit.2.1,
                by rw [show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.add_zero]
                   exact hInit.2.2⟩
            · rename_i ih htLe hremLt hqLe hinv
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have htLt : t.toNat < 56 := by assumption
                    have hpowT : 2 ^ t.toNat ≤ 2 ^ 55 :=
                      Nat.pow_le_pow_right (by decide) (by omega)
                    have h255 : (2 ^ 55 : Nat) = 36028797018963968 := by decide
                    have hremSh : (rem <<< 1).toNat = 2 * rem.toNat := by
                      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
                      omega
                    have hqSh : (q <<< 1).toNat = 2 * q.toNat := by
                      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
                      omega
                    have ht1 : (t + 1).toNat = t.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    sym =>
                      fsteps
                      all_goals tactic =>
                        first
                        | (rw [ht1]; omega)
                        | (have hge : d.toNat ≤ 2 * rem.toNat := by
                             have h1 : d.toNat ≤ (rem <<< 1).toNat := by assumption
                             rwa [hremSh] at h1
                           have hremSub : ((rem <<< 1) - d).toNat = 2 * rem.toNat - d.toNat := by
                             rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hremSh]; exact hge),
                               hremSh]
                           have hq1 : ((q <<< 1) + 1).toNat = 2 * q.toNat + 1 := by
                             rw [BitVec.toNat_add, hqSh, show (1 : BitVec 64).toNat = 1 from rfl,
                               Nat.mod_eq_of_lt (by omega)]
                           have hqNewLe : 2 * q.toNat + 1 ≤ 2 ^ (t.toNat + 1) := by
                             have hmul : (2 * q.toNat + 1) * d.toNat ≤
                                 2 ^ (k.toNat + (t.toNat + 1)) := by
                               rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc,
                                 show k.toNat + (t.toNat + 1) = (k.toNat + t.toNat) + 1 by omega,
                                 Nat.pow_succ]
                               omega
                             have h2mul : 2 ^ (k.toNat + (t.toNat + 1)) ≤
                                 2 ^ (t.toNat + 1) * d.toNat := by
                               rw [show k.toNat + (t.toNat + 1) = (t.toNat + 1) + k.toNat by omega,
                                 Nat.pow_add]
                               exact Nat.mul_le_mul_left _ hdGe
                             exact Nat.le_of_mul_le_mul_right (Nat.le_trans hmul h2mul) hdPos
                           refine ⟨rfl, by rw [ht1]; omega, by rw [hremSub]; omega,
                             by rw [hq1, ht1]; exact hqNewLe, ?_⟩
                           rw [hq1, hremSub, ht1,
                             show k.toNat + (t.toNat + 1) = (k.toNat + t.toNat) + 1 by omega,
                             Nat.pow_succ, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega)
                        | (have hlt : 2 * rem.toNat < d.toNat := by
                             have h1 : ¬(d.toNat ≤ (rem <<< 1).toNat) := by assumption
                             rw [hremSh] at h1; omega
                           refine ⟨rfl, by rw [ht1]; omega, by rw [hremSh]; omega,
                             by rw [hqSh, ht1, Nat.pow_succ]; omega, ?_⟩
                           rw [hqSh, hremSh, ht1,
                             show k.toNat + (t.toNat + 1) = (k.toNat + t.toNat) + 1 by omega,
                             Nat.pow_succ, Nat.mul_assoc]; omega)
                · ftactic =>
                    have htEq : t.toNat = 56 := by
                      have hnot : ¬(t.toNat < BitVec.toNat (56 : BitVec 64)) := by assumption
                      rw [show BitVec.toNat (56 : BitVec 64) = 56 from rfl] at hnot; omega
                    rw [htEq] at hqLe hinv
                    have h256 : (2 ^ 56 : Nat) = 72057594037927936 := by decide
                    have hq1 : (q + 1).toNat = q.toNat + 1 := by
                      rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    sym =>
                      fsteps
                      all_goals tactic =>
                        first
                        | (rw [hq1]; omega)
                        | omega
                        | (intro h0; exact absurd h0 (by assumption))
                        | (intro _; rw [hq1, Nat.add_mul, Nat.one_mul]; omega)
                        | (intro _; omega)
                        | (intro hne; exact absurd (by assumption) hne)
                        | (intro _; have hrem0 : rem.toNat = 0 := by
                             have h0 : rem = 0 := by assumption
                             rw [h0]; rfl
                           omega)
      · sym =>
          fsteps
          · tactic =>
              have hge : d ≤ 1#64 <<< (k.toNat % 64) := BitVec.le_def.mpr (by assumption)
              have hq : initQ = (1 : BitVec 64) := ite_eq_left hge
              have hr : initRem = (1 : BitVec 64) <<< (k.toNat % 64) - d := ite_eq_left hge
              rw [← hr, ← hq]; exact hJ0
          · tactic =>
              have hlt : ¬(d ≤ 1#64 <<< (k.toNat % 64)) := by
                rw [BitVec.le_def]; exact by assumption
              have hq : initQ = (0 : BitVec 64) := ite_eq_right hlt
              have hr : initRem = (1 : BitVec 64) <<< (k.toNat % 64) := ite_eq_right hlt
              rw [← hr, ← hq]; exact hJ0

public theorem slvs_ball_inv_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec)
    (hDiv : Γ.Has "slvs_div_pow2_ceil" slvsDivPow2CeilSpec) :
    ∀ xs m Q X, slvsBallInvSpec xs m Q X → Func.wp Γ slvs_ball_inv.body xs m Q X := by
  dsimp [slvs_ball_inv]
  rintro ⟨resPtr, bPtr, ⟨⟩⟩ m Q X ⟨wb, R, ⟨hldM, hldR, hldE, hWfB⟩, hmSlot, hQ⟩
  unfold Func.wp slvs_ball_inv_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨_, hldM, ?_⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          refine ⟨_, hldR, ?_⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              refine ⟨_, hldE, ?_⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine hIndet _ m _ X ⟨R, hmSlot, fun w m' hwf henc hm' =>
                      hQ w m' hwf (fun _ => indet_of_encloses_all henc)
                        (fun x _ _ => henc x⁻¹) hm'⟩
                · ftactic =>
                    have hfin : wb.rad_m ≠ fb64IndetRad := hc
                    have hwfF := hWfB.resolve_left hfin
                    have hmaxMid : wb.mid_m.toInt.natAbs < 2 ^ 60 := by
                      have h := hwfF.1; unfold fb64MaxMid at h
                      have h1 : ((1 <<< 60 : Int) - 1) = 2 ^ 60 - 1 := by decide
                      rw [h1] at h; simp only [Int.ofNat_eq_natCast] at h; omega
                    have hmaxRad : wb.rad_m.toNat < 2 ^ 30 := by
                      have h := hwfF.2.1; unfold fb64MaxRad at h; omega
                    have hmaxExp : wb.exp.toInt.natAbs ≤ 2 ^ 29 := by
                      have h := hwfF.2.2; unfold fb64MaxExp at h
                      have h1 : (1 <<< 29 : Int) = 2 ^ 29 := by decide
                      rw [h1] at h; simp only [Int.ofNat_eq_natCast] at h; omega
                    have hsext : (wb.exp.signExtend 64).toInt = wb.exp.toInt :=
                      BitVec.toInt_signExtend_of_le (by decide)
                    have hrN : (wb.rad_m.setWidth 64).toNat = wb.rad_m.toNat :=
                      (slvs_bv32_setWidth64_toInt wb.rad_m).2
                    have h263 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
                    have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
                    have h260 : (2 ^ 60 : Nat) = 1152921504606846976 := by decide
                    have h261 : (2 ^ 61 : Nat) = 2305843009213693952 := by decide
                    let bnegBV : BitVec 64 := if wb.mid_m.toInt < 0 then 1#64 else 0#64
                    let amBV : BitVec 64 := if wb.mid_m.toInt < 0 then 0#64 - wb.mid_m else wb.mid_m
                    have habsN : amBV.toNat = wb.mid_m.toInt.natAbs :=
                      slvs_bv64_abs_toNat wb.mid_m (by omega)
                    refine wp_join1_pure_ball bnegBV ?_ (fun J hJ => ?_)
                    · intro _
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join1_pure_ball amBV ?_ (fun J2 hJ2 => ?_)
                          · intro _
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                  refine hIndet _ m _ X ⟨R, hmSlot, fun w m' hwf henc hm' =>
                                    hQ w m' hwf (fun _ => indet_of_encloses_all henc)
                                      (fun x _ _ => henc x⁻¹) hm'⟩
                              · ftactic =>
                                  have hgtR : wb.rad_m.toNat < wb.mid_m.toInt.natAbs := by
                                    rw [Nat.mod_eq_of_lt (by omega)] at hc; omega
                                  have hbloN : (amBV - wb.rad_m.setWidth 64).toNat =
                                      wb.mid_m.toInt.natAbs - wb.rad_m.toNat := by
                                    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega),
                                      habsN, hrN]
                                  have hbhiN : (amBV + wb.rad_m.setWidth 64).toNat =
                                      wb.mid_m.toInt.natAbs + wb.rad_m.toNat := by
                                    rw [BitVec.toNat_add, habsN, hrN, Nat.mod_eq_of_lt (by omega)]
                                  have hbloNe : (amBV - wb.rad_m.setWidth 64) ≠ 0#64 := fun h0 => by
                                    have := congrArg BitVec.toNat h0; rw [hbloN] at this
                                    change wb.mid_m.toInt.natAbs - wb.rad_m.toNat = 0 at this
                                    omega
                                  obtain ⟨hclzLe, hpowLo, _⟩ := slvs_bv64_clz_props hbloNe
                                  let kNat := 63 - (amBV - wb.rad_m.setWidth 64).clz.toNat
                                  have hkN : ((63 : BitVec 64) -
                                      (amBV - wb.rad_m.setWidth 64).clz).toNat = kNat := by
                                    rw [BitVec.toNat_sub_of_le
                                      (by rw [BitVec.le_def]; change _ ≤ 63; omega)]; rfl
                                  have hkLe59 : kNat ≤ 59 :=
                                    Classical.byContradiction fun hgt59 => by
                                      have hge60 : 60 ≤ kNat := by omega
                                      have hp := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge60
                                      dsimp only [kNat] at hp
                                      rw [hbloN] at hpowLo; omega
                                  apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                  refine hDiv _ m _ X ⟨by rw [hkN]; exact hkLe59,
                                    by rw [hkN, hbhiN]; dsimp only [kNat]
                                       rw [hbloN] at hpowLo; omega,
                                    by rw [hbhiN]; omega, fun qLo hqLoB hqLoMul _ => ?_⟩
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                      refine hDiv _ m _ X ⟨by rw [hkN]; exact hkLe59,
                                        by rw [hkN]; exact hpowLo,
                                        by rw [hbloN]; omega, fun qHi hqHiB _ hqHiMul => ?_⟩
                                      have hLoQ : qLo.toNat *
                                          (wb.mid_m.toInt.natAbs + wb.rad_m.toNat) ≤
                                          2 ^ (kNat + 56) := by
                                        have h1 := hqLoMul rfl; rwa [hkN, hbhiN] at h1
                                      have hHiQ : 2 ^ (kNat + 56) ≤
                                          qHi.toNat * (wb.mid_m.toInt.natAbs - wb.rad_m.toNat) := by
                                        have h1 := hqHiMul (by decide); rwa [hkN, hbloN] at h1
                                      have hqLe : qLo.toNat ≤ qHi.toNat := by
                                        have h1 : qLo.toNat *
                                            (wb.mid_m.toInt.natAbs - wb.rad_m.toNat) ≤
                                            qHi.toNat *
                                              (wb.mid_m.toInt.natAbs - wb.rad_m.toNat) :=
                                          Nat.le_trans (Nat.mul_le_mul_left _ (by omega))
                                            (Nat.le_trans hLoQ hHiQ)
                                        exact Nat.le_of_mul_le_mul_right h1 (by omega)
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          have h256 : (2 ^ 56 : Nat) = 72057594037927936 := by
                                            decide
                                          have hmidN : ((qLo + qHi) >>> 1).toNat =
                                              (qLo.toNat + qHi.toNat) / 2 := by
                                            rw [BitVec.toNat_ushiftRight, BitVec.toNat_add,
                                              Nat.mod_eq_of_lt (by omega),
                                              Nat.shiftRight_eq_div_pow]
                                          have hradN :
                                              (((qHi - qLo) + 1) >>> 1).toNat =
                                                (qHi.toNat - qLo.toNat + 1) / 2 := by
                                            rw [BitVec.toNat_ushiftRight, BitVec.toNat_add,
                                              BitVec.toNat_sub_of_le
                                                (by rw [BitVec.le_def]; exact hqLe),
                                              show (1 : BitVec 64).toNat = 1 from rfl,
                                              Nat.mod_eq_of_lt (by omega),
                                              Nat.shiftRight_eq_div_pow]
                                          have h264I : (2 ^ 64 : Int) = 18446744073709551616 := by
                                            decide
                                          have hS_toInt : (((63 : BitVec 64) -
                                              (amBV - wb.rad_m.setWidth 64).clz) +
                                                (56 : BitVec 64)).toInt =
                                              Int.ofNat (kNat + 56) := by
                                            have hSN : (((63 : BitVec 64) -
                                                (amBV - wb.rad_m.setWidth 64).clz) +
                                                  (56 : BitVec 64)).toNat = kNat + 56 := by
                                              rw [BitVec.toNat_add, hkN,
                                                show (56 : BitVec 64).toNat = 56 from rfl,
                                                Nat.mod_eq_of_lt (by omega)]
                                            have h := BitVec.toInt_eq_toNat_cond
                                              (((63 : BitVec 64) -
                                                (amBV - wb.rad_m.setWidth 64).clz) +
                                                  (56 : BitVec 64))
                                            rw [hSN] at h
                                            simp only [show 2 * (kNat + 56) < 2 ^ 64 by omega,
                                              ↓reduceIte] at h
                                            simpa [Int.ofNat_eq_natCast] using h
                                          have hOutE : ((0#64 - wb.exp.signExtend 64) -
                                              (((63 : BitVec 64) -
                                                (amBV - wb.rad_m.setWidth 64).clz) +
                                                  (56 : BitVec 64))).toInt =
                                              -wb.exp.toInt - Int.ofNat (kNat + 56) := by
                                            have hnegE : (0#64 - wb.exp.signExtend 64).toInt =
                                                -wb.exp.toInt := by
                                              rw [BitVec.zero_sub, BitVec.toInt_neg, hsext,
                                                Int.bmod_eq_of_le (by omega) (by omega)]
                                            rw [BitVec.toInt_sub, hnegE, hS_toInt]
                                            simp only [Int.ofNat_eq_natCast]
                                            rw [Int.bmod_eq_of_le (by omega) (by omega)]
                                          apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                          refine hPack _ m _ X ⟨R,
                                            by rw [hOutE]; simp only [Int.ofNat_eq_natCast]; omega,
                                            hmSlot, fun w m' hwf henc hm' =>
                                              hQ w m' hwf (fun hbad => by
                                                rcases hbad with h1 | h2
                                                · exact absurd h1 hfin
                                                · omega)
                                                (fun x hx _ => ?_) hm'⟩
                                          have hinv := slvs_ball_inv_sound hfin hgtR hLoQ hHiQ
                                            hqLe hx
                                          dsimp only at hinv
                                          have hbnegIff : bnegBV ≠ 0#64 ↔ wb.mid_m.toInt < 0 := by
                                            dsimp only [bnegBV]
                                            by_cases hneg : wb.mid_m.toInt < 0
                                            · rw [ite_eq_left hneg]
                                              exact ⟨fun _ => hneg, fun _ => by decide⟩
                                            · rw [ite_eq_right hneg]
                                              exact ⟨fun h => absurd rfl h, fun h => absurd h hneg⟩
                                          refine henc x⁻¹ ?_ ?_
                                          · rw [hmidN, hradN, hOutE]
                                            by_cases hneg : wb.mid_m.toInt < 0
                                            · rw [ite_eq_left hneg] at hinv
                                              rw [ite_eq_left (hbnegIff.mpr hneg)]; exact hinv.2.1
                                            · rw [ite_eq_right hneg] at hinv
                                              rw [ite_eq_right (fun h => hneg (hbnegIff.mp h))]
                                              exact hinv.2.1
                                          · rw [hmidN, hradN, hOutE]
                                            by_cases hneg : wb.mid_m.toInt < 0
                                            · rw [ite_eq_left hneg] at hinv
                                              rw [ite_eq_left (hbnegIff.mpr hneg)]; exact hinv.2.2
                                            · rw [ite_eq_right hneg] at hinv
                                              rw [ite_eq_right (fun h => hneg (hbnegIff.mp h))]
                                              exact hinv.2.2
                          · sym =>
                              fsteps
                              · tactic =>
                                  have hneg : wb.mid_m.toInt < 0 := by
                                    have hne : bnegBV ≠ 0#64 := by assumption
                                    by_cases hn : wb.mid_m.toInt < 0
                                    · exact hn
                                    · exfalso; dsimp only [bnegBV] at hne
                                      rw [ite_eq_right hn] at hne; exact hne rfl
                                  have heq : 0#64 - wb.mid_m = amBV := (ite_eq_left hneg).symm
                                  simpa [heq] using hJ2
                              · tactic =>
                                  have hnn : ¬(wb.mid_m.toInt < 0) := fun hn => by
                                    have hz : bnegBV = 0#64 := by assumption
                                    dsimp only [bnegBV] at hz
                                    rw [ite_eq_left hn] at hz
                                    exact (by decide : (1#64 : BitVec 64) ≠ 0#64) hz
                                  have heq : wb.mid_m = amBV := (ite_eq_right hnn).symm
                                  simpa [heq] using hJ2
                    · sym =>
                        fsteps
                        · tactic =>
                            have hneg : wb.mid_m.toInt < 0 :=
                              BitVec.slt_iff_toInt_lt.mp (by assumption)
                            have heq : (1#64 : BitVec 64) = bnegBV := (ite_eq_left hneg).symm
                            simpa [heq] using hJ
                        · tactic =>
                            have hnn : ¬(wb.mid_m.toInt < 0) := fun h =>
                              Bool.false_ne_true
                                ((by assumption : wb.mid_m.slt 0#64 = false).symm.trans
                                  (BitVec.slt_iff_toInt_lt.mpr h))
                            have heq : (0#64 : BitVec 64) = bnegBV := (ite_eq_right hnn).symm
                            simpa [heq] using hJ

/-! ## 7. `slvs_isqrt_shl_wp` & `slvs_ball_sqrt_wp` (fns 15–16) -/

public theorem slvs_isqrt_shl_wp (Γ : Env) :
    ∀ xs m Q X, slvsIsqrtShlSpec xs m Q X → Func.wp Γ slvs_isqrt_shl.body xs m Q X := by
  dsimp [slvs_isqrt_shl]
  rintro ⟨x, shift, roundUp, ⟨⟩⟩ m Q X ⟨hxLt, hshCases, hQ⟩
  unfold Func.wp slvs_isqrt_shl_body
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have h261 : (2 ^ 61 : Nat) = 2305843009213693952 := by decide
  have h260 : (2 ^ 60 : Nat) = 1152921504606846976 := by decide
  have h259 : (2 ^ 59 : Nat) = 576460752303423488 := by decide
  have hx128 : (x >>> ((64#64 - shift).toNat % 64)).toNat * 2 ^ 64 +
      (x <<< (shift.toNat % 64)).toNat = x.toNat * 2 ^ shift.toNat := by
    have h64s : (64#64 - shift).toNat = 64 - shift.toNat := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change shift.toNat ≤ 64; omega)]; rfl
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h64s,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hpow : 2 ^ 64 = 2 ^ (64 - shift.toNat) * 2 ^ shift.toNat := by
      rw [← Nat.pow_add]; congr 1; omega
    have hmul : x.toNat * 2 ^ shift.toNat / 2 ^ 64 = x.toNat / 2 ^ (64 - shift.toNat) := by
      rw [hpow, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos shift.toNat)]
    rw [← hmul]; exact Nat.div_add_mod' (x.toNat * 2 ^ shift.toNat) (2 ^ 64)
  have hxLt118 : x.toNat * 2 ^ shift.toNat < 2 ^ 118 := by
    have hp : 2 ^ shift.toNat ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : x.toNat * 2 ^ shift.toNat < 2 ^ 61 * 2 ^ 57 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hxLt (Nat.two_pow_pos _))
        (Nat.mul_le_mul_left _ hp)
    rwa [← Nat.pow_add] at h1
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (lo, hi, t, ()) ml =>
          ml = m ∧ t.toNat ≤ 60 ∧ lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ 2 ^ 60 ∧
          hi.toNat - lo.toNat = 2 ^ (60 - t.toNat) ∧
          lo.toNat * lo.toNat ≤ x.toNat * 2 ^ shift.toNat ∧
          x.toNat * 2 ^ shift.toNat < hi.toNat * hi.toNat)
        (μ := fun (_, _, t, ()) => 60 - t.toNat)
      · fjump
        refine ⟨rfl, Nat.zero_le 60, by decide, by decide, by decide, Nat.zero_le _, ?_⟩
        have h120 : 2 ^ 118 ≤ (2 ^ 60) * (2 ^ 60) := by
          rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide)
        change x.toNat * 2 ^ shift.toNat < (2 ^ 60) * (2 ^ 60); omega
      · rename_i ih htLe hloLe hhiLe hdiff hloSq hhiSq
        have hsh64Eq : (2 ^ 64 - shift.toNat + BitVec.toNat (64 : BitVec 64)) % 2 ^ 64 % 64 =
            (64#64 - shift).toNat % 64 := by rw [BitVec.toNat_sub]; rfl
        sym =>
          fsteps_nogrp
          · ftactic =>
              have htLt : t.toNat < 60 := by assumption
              have hmidN : ((lo + hi) >>> 1).toNat = (lo.toNat + hi.toNat) / 2 := by
                rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega),
                  Nat.shiftRight_eq_div_pow]
              have hhiMod : ((lo + hi) >>> 1).toNat * ((lo + hi) >>> 1).toNat / 2 ^ 64 % 2 ^ 64 =
                  (BitVec.ofNat 64 (((lo + hi) >>> 1).toNat *
                    ((lo + hi) >>> 1).toNat / 2 ^ 64)).toNat := by
                rw [BitVec.toNat_ofNat]
              have hloMod : ((lo + hi) >>> 1).toNat * ((lo + hi) >>> 1).toNat % 2 ^ 64 =
                  (((lo + hi) >>> 1) * ((lo + hi) >>> 1)).toNat := by
                rw [BitVec.toNat_mul]
              have ht1 : (t + 1).toNat = t.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              have heven : 2 ^ (60 - t.toNat) = 2 * 2 ^ (60 - (t.toNat + 1)) := by
                rw [show 60 - t.toNat = (60 - (t.toNat + 1)) + 1 by omega, Nat.pow_succ,
                  Nat.mul_comm]
              sym =>
                fsteps
                all_goals tactic =>
                  try rw [hsh64Eq] at *
                  try rw [hhiMod] at *
                  try rw [hloMod] at *
                  first
                  | (rw [ht1]; omega)
                  | (have hcmp : ((lo + hi) >>> 1).toNat * ((lo + hi) >>> 1).toNat ≤
                         x.toNat * 2 ^ shift.toNat := by
                       rw [← hx128, ← slvs_umul128_eq]
                       exact slvs_u128_le_iff.mp (by
                         first
                         | exact Or.inl (by assumption)
                         | exact Or.inr ⟨by assumption, by assumption⟩)
                     exact ⟨rfl, by rw [ht1]; omega, by rw [hmidN]; omega, hhiLe,
                       by rw [hmidN, ht1]; omega, hcmp, hhiSq⟩)
                  | (have hcmp : x.toNat * 2 ^ shift.toNat <
                         ((lo + hi) >>> 1).toNat * ((lo + hi) >>> 1).toNat := by
                       rw [← hx128, ← slvs_umul128_eq]
                       exact Classical.byContradiction fun hle => by
                         have hge := Nat.le_of_not_lt hle
                         rcases slvs_u128_le_iff.mpr hge with hlt | ⟨heq, hle'⟩
                         · exact (by assumption : ¬(_ < _)) hlt
                         · first
                           | exact (by assumption : ¬(_ ≤ _)) hle'
                           | exact (by assumption : _ ≠ _) heq
                     exact ⟨rfl, by rw [ht1]; omega, by rw [hmidN]; omega,
                       by rw [hmidN]; omega, by rw [hmidN, ht1]; omega, hloSq, hcmp⟩)
          · ftactic =>
              have htEq : t.toNat = 60 := by
                have hnot : ¬(t.toNat < BitVec.toNat (60 : BitVec 64)) := by assumption
                rw [show BitVec.toNat (60 : BitVec 64) = 60 from rfl] at hnot; omega
              rw [htEq] at hdiff
              have hhiEq : hi.toNat = lo.toNat + 1 := by
                change hi.toNat - lo.toNat = 1 at hdiff; omega
              rw [hhiEq] at hhiSq
              have hloLt59 : lo.toNat < 2 ^ 59 := Classical.byContradiction fun hge => by
                have h1 : 2 ^ 59 ≤ lo.toNat := by omega
                have h2 : 2 ^ 118 ≤ lo.toNat * lo.toNat := by
                  have := Nat.mul_le_mul h1 h1; rwa [← Nat.pow_add] at this
                omega
              have hlo1N : (lo + 1).toNat = lo.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              sym =>
                fsteps
                all_goals tactic =>
                  try rw [hsh64Eq] at *
                  first
                  | (rw [hlo1N]; omega)
                  | omega
                  | (intro h0; exact absurd h0 (by assumption))
                  | (intro _; rw [hlo1N]; exact Nat.le_of_lt hhiSq)
                  | (intro _; exact ⟨hloSq, hhiSq⟩)
                  | (intro hne; first
                      | exact absurd (by assumption) hne
                      | (have heqH : BitVec.ofNat 64 (lo.toNat * lo.toNat / 2 ^ 64) =
                           x >>> ((64#64 - shift).toNat % 64) := by assumption
                         have heqL : lo * lo = x <<< (shift.toNat % 64) := by assumption
                         have hsqEq : lo.toNat * lo.toNat = x.toNat * 2 ^ shift.toNat := by
                           rw [← hx128, ← slvs_umul128_eq, heqH, heqL]
                         exact Nat.le_of_eq hsqEq.symm))

public theorem slvs_ball_sqrt_wp (Γ : Env)
    (hIndet : Γ.Has "brep_fb64_set_indet" brepFb64SetIndetSpec)
    (hPack : Γ.Has "brep_fb64_pack" brepFb64PackSpec)
    (hSqrt : Γ.Has "slvs_isqrt_shl" slvsIsqrtShlSpec) :
    ∀ xs m Q X, slvsBallSqrtSpec xs m Q X → Func.wp Γ slvs_ball_sqrt.body xs m Q X := by
  dsimp [slvs_ball_sqrt]
  rintro ⟨resPtr, aPtr, ⟨⟩⟩ m Q X ⟨wa, R, ⟨hldM, hldR, hldE, hWfA⟩, hmSlot, hQ⟩
  unfold Func.wp slvs_ball_sqrt_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine ⟨_, hldM, ?_⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          refine ⟨_, hldR, ?_⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              refine ⟨_, hldE, ?_⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine hIndet _ m _ X ⟨R, hmSlot, fun w m' hwf henc hm' =>
                      hQ w m' hwf (fun _ => indet_of_encloses_all henc)
                        (fun x _ _ => henc (cSqrt x)) hm'⟩
                · ftactic =>
                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                    refine hIndet _ m _ X ⟨R, hmSlot, fun w m' hwf henc hm' =>
                      hQ w m' hwf (fun _ => indet_of_encloses_all henc)
                        (fun x _ _ => henc (cSqrt x)) hm'⟩
                · ftactic =>
                    have hfin : wa.rad_m ≠ fb64IndetRad := by assumption
                    obtain ⟨hrI, hrN⟩ := slvs_bv32_setWidth64_toInt wa.rad_m
                    have hge : Int.ofNat wa.rad_m.toNat ≤ wa.mid_m.toInt := by
                      have hnot : wa.mid_m.slt (wa.rad_m.setWidth 64) ≠ true :=
                        Bool.eq_false_iff.mp (by assumption)
                      have h : ¬(wa.mid_m.toInt < Int.ofNat wa.rad_m.toNat) := fun hlt =>
                        hnot (BitVec.slt_iff_toInt_lt.mpr (by rw [hrI]; exact hlt))
                      simp only [Int.ofNat_eq_natCast] at h ⊢; omega
                    let w0 : Fb64Word := ⟨0#64, 0#32, 0#32⟩
                    have hWf0 : w0.Wf := Or.inr ⟨by decide, by decide, by decide⟩
                    obtain ⟨hok0, hok1, hok2, hm'⟩ := slvs_fb64Slot_store w0 hmSlot
                    have hwfF := hWfA.resolve_left hfin
                    have hmaxMid : wa.mid_m.toInt.natAbs < 2 ^ 60 := by
                      have h := hwfF.1; unfold fb64MaxMid at h
                      have h1 : ((1 <<< 60 : Int) - 1) = 2 ^ 60 - 1 := by decide
                      rw [h1] at h; simp only [Int.ofNat_eq_natCast] at h; omega
                    have hmaxRad : wa.rad_m.toNat < 2 ^ 30 := by
                      have h := hwfF.2.1; unfold fb64MaxRad at h; omega
                    have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
                    have h260 : (2 ^ 60 : Nat) = 1152921504606846976 := by decide
                    have hmN : wa.mid_m.toNat = wa.mid_m.toInt.natAbs := by
                      have hxt := BitVec.toInt_eq_toNat_cond wa.mid_m
                      simp only [Int.ofNat_eq_natCast] at hge hmaxMid
                      split at hxt <;> omega
                    have hahi0 : wa.mid_m.toInt.natAbs + wa.rad_m.toNat = 0 := by
                      have h0 : wa.mid_m + wa.rad_m.setWidth 64 = 0#64 := by assumption
                      have := congrArg BitVec.toNat h0
                      rw [BitVec.toNat_add, hmN, hrN, Nat.mod_eq_of_lt (by omega)] at this
                      exact this
                    sym =>
                      fsteps
                      tactic =>
                        refine ⟨hok0, hok1, hok2, hQ w0 _ hWf0 (fun hbad => by
                          rcases hbad with h1 | h2
                          · exact absurd h1 hfin
                          · simp only [Int.ofNat_eq_natCast] at hge h2; omega)
                          (fun x hx _ => ?_) hm'⟩
                        have hb := hx.resolve_left hfin
                        have hm0 : wa.mid_m.toInt = 0 := by
                          simp only [Int.ofNat_eq_natCast] at hge; omega
                        have hr0 : wa.rad_m.toNat = 0 := by omega
                        rw [hm0, hr0] at hb
                        have hd0 : dyadicVal (0 - Int.ofNat 0) wa.exp.toInt = 0 := dyadicVal_zero _
                        have hd1 : dyadicVal (0 + Int.ofNat 0) wa.exp.toInt = 0 := dyadicVal_zero _
                        rw [hd0, hd1] at hb
                        have hx0 : x = 0 := CReal.le_antisymm hb.2 hb.1
                        rw [hx0]
                        have hsq0 : cSqrt 0 = 0 := by
                          have h1 := cSqrt_mul_self (CReal.le_refl (0 : CReal))
                          rcases CReal.mul_eq_zero_iff.mp h1 with h | h <;> exact h
                        rw [hsq0]
                        have hz0 : dyadicVal (0 - Int.ofNat 0) 0 = 0 := dyadicVal_zero 0
                        have hz1 : dyadicVal (0 + Int.ofNat 0) 0 = 0 := dyadicVal_zero 0
                        exact Or.inr ⟨
                          by change CReal.ofRat (dyadicVal (0 - Int.ofNat 0) 0) ≤ 0
                             rw [hz0]; exact CReal.le_refl 0,
                          by change 0 ≤ CReal.ofRat (dyadicVal (0 + Int.ofNat 0) 0)
                             rw [hz1]; exact CReal.le_refl 0⟩
                · ftactic =>
                    have hfin : wa.rad_m ≠ fb64IndetRad := by assumption
                    obtain ⟨hrI, hrN⟩ := slvs_bv32_setWidth64_toInt wa.rad_m
                    have hge : Int.ofNat wa.rad_m.toNat ≤ wa.mid_m.toInt := by
                      have hnot : wa.mid_m.slt (wa.rad_m.setWidth 64) ≠ true :=
                        Bool.eq_false_iff.mp (by assumption)
                      have h : ¬(wa.mid_m.toInt < Int.ofNat wa.rad_m.toNat) := fun hlt =>
                        hnot (BitVec.slt_iff_toInt_lt.mpr (by rw [hrI]; exact hlt))
                      simp only [Int.ofNat_eq_natCast] at h ⊢; omega
                    have hwfF := hWfA.resolve_left hfin
                    have hmaxMid : wa.mid_m.toInt.natAbs < 2 ^ 60 := by
                      have h := hwfF.1; unfold fb64MaxMid at h
                      have h1 : ((1 <<< 60 : Int) - 1) = 2 ^ 60 - 1 := by decide
                      rw [h1] at h; simp only [Int.ofNat_eq_natCast] at h; omega
                    have hmaxRad : wa.rad_m.toNat < 2 ^ 30 := by
                      have h := hwfF.2.1; unfold fb64MaxRad at h; omega
                    have hmaxExp : wa.exp.toInt.natAbs ≤ 2 ^ 29 := by
                      have h := hwfF.2.2; unfold fb64MaxExp at h
                      have h1 : (1 <<< 29 : Int) = 2 ^ 29 := by decide
                      rw [h1] at h; simp only [Int.ofNat_eq_natCast] at h; omega
                    have hsext : (wa.exp.signExtend 64).toInt = wa.exp.toInt :=
                      BitVec.toInt_signExtend_of_le (by decide)
                    have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
                    have h264I : (2 ^ 64 : Int) = 18446744073709551616 := by decide
                    have h260 : (2 ^ 60 : Nat) = 1152921504606846976 := by decide
                    have h261 : (2 ^ 61 : Nat) = 2305843009213693952 := by decide
                    have h259 : (2 ^ 59 : Nat) = 576460752303423488 := by decide
                    have hmN : wa.mid_m.toNat = wa.mid_m.toInt.natAbs := by
                      have hxt := BitVec.toInt_eq_toNat_cond wa.mid_m
                      simp only [Int.ofNat_eq_natCast] at hge hmaxMid
                      split at hxt <;> omega
                    have hradLeM : wa.rad_m.toNat ≤ wa.mid_m.toInt.natAbs := by
                      simp only [Int.ofNat_eq_natCast] at hge; omega
                    have haloN : (wa.mid_m - wa.rad_m.setWidth 64).toNat =
                        wa.mid_m.toInt.natAbs - wa.rad_m.toNat := by
                      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hmN, hrN]; exact hradLeM),
                        hmN, hrN]
                    have hahiN : (wa.mid_m + wa.rad_m.setWidth 64).toNat =
                        wa.mid_m.toInt.natAbs + wa.rad_m.toNat := by
                      rw [BitVec.toNat_add, hmN, hrN, Nat.mod_eq_of_lt (by omega)]
                    let shBV : BitVec 64 :=
                      if (wa.exp.signExtend 64 &&& 1#64) ≠ 0#64 then 57#64 else 56#64
                    have hshCases : shBV.toNat = 56 ∨ shBV.toNat = 57 := by
                      dsimp only [shBV]
                      by_cases hodd : (wa.exp.signExtend 64 &&& 1#64) ≠ 0#64
                      · rw [ite_eq_left hodd]; exact Or.inr rfl
                      · rw [ite_eq_right hodd]; exact Or.inl rfl
                    have hParity : (wa.exp.toInt - Int.ofNat shBV.toNat) % 2 = 0 := by
                      have hmod2 : ((wa.exp.signExtend 64) &&& 1#64).toNat =
                          (wa.exp.signExtend 64).toNat % 2 := by
                        rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
                          Nat.and_two_pow_sub_one_eq_mod]
                      have hxt := BitVec.toInt_eq_toNat_cond (wa.exp.signExtend 64)
                      rw [hsext] at hxt
                      dsimp only [shBV]
                      by_cases hodd : (wa.exp.signExtend 64 &&& 1#64) ≠ 0#64
                      · rw [ite_eq_left hodd]
                        have h1 : (wa.exp.signExtend 64).toNat % 2 = 1 := by
                          have hne : ((wa.exp.signExtend 64) &&& 1#64).toNat ≠ 0 :=
                            fun h => hodd (BitVec.eq_of_toNat_eq h)
                          omega
                        change (wa.exp.toInt - (57 : Int)) % 2 = 0
                        split at hxt <;> omega
                      · rw [ite_eq_right hodd]
                        have h0 : (wa.exp.signExtend 64).toNat % 2 = 0 := by
                          have heq : (wa.exp.signExtend 64 &&& 1#64) = 0#64 :=
                            Classical.byContradiction hodd
                          have := congrArg BitVec.toNat heq
                          change ((wa.exp.signExtend 64) &&& 1#64).toNat = 0 at this; omega
                        change (wa.exp.toInt - (56 : Int)) % 2 = 0
                        split at hxt <;> omega
                    have hdiffI : (wa.exp.signExtend 64 - shBV).toInt =
                        wa.exp.toInt - Int.ofNat shBV.toNat := by
                      rw [BitVec.toInt_sub, hsext]
                      have hshI : shBV.toInt = Int.ofNat shBV.toNat := by
                        dsimp only [shBV]; split <;> rfl
                      rw [hshI]; simp only [Int.ofNat_eq_natCast]
                      rw [Int.bmod_eq_of_le (by omega) (by omega)]
                    let diffBV := wa.exp.signExtend 64 - shBV
                    let halfBV : BitVec 64 :=
                      if diffBV.toInt < 0 then -((-diffBV) >>> 1)
                      else diffBV >>> 1
                    have hhalfEq : halfBV.toInt + halfBV.toInt =
                        wa.exp.toInt - Int.ofNat shBV.toNat := by
                      dsimp only [halfBV]
                      have hltD : diffBV.toInt.natAbs < 2 ^ 63 := by
                        have h263 : (2 ^ 63 : Nat) = 9223372036854775808 := by decide
                        dsimp only [diffBV]; rw [hdiffI]
                        simp only [Int.ofNat_eq_natCast]; omega
                      by_cases hdn : diffBV.toInt < 0
                      · rw [ite_eq_left hdn]
                        have haN : (-diffBV).toNat = diffBV.toInt.natAbs := by
                          have := slvs_bv64_abs_toNat diffBV hltD
                          rwa [ite_eq_left hdn, BitVec.zero_sub] at this
                        have hsN : ((-diffBV) >>> 1).toNat = diffBV.toInt.natAbs / 2 := by
                          rw [BitVec.toNat_ushiftRight, haN, Nat.shiftRight_eq_div_pow]
                        have hsI : ((-diffBV) >>> 1).toInt =
                            Int.ofNat (diffBV.toInt.natAbs / 2) := by
                          have h := BitVec.toInt_eq_toNat_cond ((-diffBV) >>> 1)
                          rw [hsN] at h
                          simp only [show 2 * (diffBV.toInt.natAbs / 2) < 2 ^ 64 by omega,
                            ↓reduceIte] at h
                          simpa [Int.ofNat_eq_natCast] using h
                        rw [BitVec.toInt_neg, hsI,
                          Int.bmod_eq_of_le (by simp only [Int.ofNat_eq_natCast]; omega)
                            (by simp only [Int.ofNat_eq_natCast]; omega)]
                        have hdEq : diffBV.toInt = wa.exp.toInt - Int.ofNat shBV.toNat := hdiffI
                        rw [hdEq] at hdn ⊢
                        simp only [Int.ofNat_eq_natCast] at hParity hdn ⊢; omega
                      · rw [ite_eq_right hdn]
                        have haN : diffBV.toNat = diffBV.toInt.natAbs := by
                          have := slvs_bv64_abs_toNat diffBV hltD
                          rwa [ite_eq_right hdn] at this
                        have hsN : (diffBV >>> 1).toNat = diffBV.toInt.natAbs / 2 := by
                          rw [BitVec.toNat_ushiftRight, haN, Nat.shiftRight_eq_div_pow]
                        have hsI : (diffBV >>> 1).toInt =
                            Int.ofNat (diffBV.toInt.natAbs / 2) := by
                          have h := BitVec.toInt_eq_toNat_cond (diffBV >>> 1)
                          rw [hsN] at h
                          simp only [show 2 * (diffBV.toInt.natAbs / 2) < 2 ^ 64 by omega,
                            ↓reduceIte] at h
                          simpa [Int.ofNat_eq_natCast] using h
                        rw [hsI]
                        have hdEq : diffBV.toInt = wa.exp.toInt - Int.ofNat shBV.toNat := hdiffI
                        rw [hdEq] at hdn ⊢
                        simp only [Int.ofNat_eq_natCast] at hParity hdn ⊢; omega
                    refine wp_join1_pure_ball shBV ?_ (fun J1 hJ1 => ?_)
                    · intro _
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join1_pure_ball halfBV ?_ (fun J2 hJ2 => ?_)
                          · intro _
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                refine hSqrt _ m _ X ⟨by rw [haloN]; omega, hshCases,
                                  fun sLo hsLoB hsLoSq _ => ?_⟩
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                    refine hSqrt _ m _ X ⟨by rw [hahiN]; omega, hshCases,
                                      fun sHi hsHiB _ hsHiSq => ?_⟩
                                    have hLoSq : sLo.toNat * sLo.toNat ≤
                                        (wa.mid_m.toInt.natAbs - wa.rad_m.toNat) *
                                          2 ^ shBV.toNat := by
                                      have h1 := (hsLoSq rfl).1; rwa [haloN] at h1
                                    have hHiSq : (wa.mid_m.toInt.natAbs + wa.rad_m.toNat) *
                                        2 ^ shBV.toNat ≤ sHi.toNat * sHi.toNat := by
                                      have h1 := hsHiSq (by decide); rwa [hahiN] at h1
                                    have hsLe : sLo.toNat ≤ sHi.toNat :=
                                      Classical.byContradiction fun hgt => by
                                        have h1 : sHi.toNat + 1 ≤ sLo.toNat := by omega
                                        have h2 : (sHi.toNat + 1) * (sHi.toNat + 1) ≤
                                            sLo.toNat * sLo.toNat := Nat.mul_le_mul h1 h1
                                        have h3 : (wa.mid_m.toInt.natAbs - wa.rad_m.toNat) *
                                            2 ^ shBV.toNat ≤
                                            (wa.mid_m.toInt.natAbs + wa.rad_m.toNat) *
                                              2 ^ shBV.toNat := Nat.mul_le_mul_right _ (by omega)
                                        have : sHi.toNat * sHi.toNat <
                                            (sHi.toNat + 1) * (sHi.toNat + 1) := by
                                          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
                                          omega
                                        omega
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        have hmidN : ((sLo + sHi) >>> 1).toNat =
                                            (sLo.toNat + sHi.toNat) / 2 := by
                                          rw [BitVec.toNat_ushiftRight, BitVec.toNat_add,
                                            Nat.mod_eq_of_lt (by omega),
                                            Nat.shiftRight_eq_div_pow]
                                        have hradN :
                                            (((sHi - sLo) + 1) >>> 1).toNat =
                                              (sHi.toNat - sLo.toNat + 1) / 2 := by
                                          rw [BitVec.toNat_ushiftRight, BitVec.toNat_add,
                                            BitVec.toNat_sub_of_le
                                              (by rw [BitVec.le_def]; exact hsLe),
                                            show (1 : BitVec 64).toNat = 1 from rfl,
                                            Nat.mod_eq_of_lt (by omega),
                                            Nat.shiftRight_eq_div_pow]
                                        apply wp_call_of_spec; dsimp only [vals, Arg.val]
                                        refine hPack _ m _ X ⟨R,
                                          by simp only [Int.ofNat_eq_natCast] at hhalfEq ⊢; omega,
                                          hmSlot, fun w m' hwf henc hm' =>
                                            hQ w m' hwf (fun hbad => by
                                              rcases hbad with h1 | h2
                                              · exact absurd h1 hfin
                                              · simp only [Int.ofNat_eq_natCast] at hge h2; omega)
                                              (fun x hx _ => ?_) hm'⟩
                                        have hsq := slvs_ball_sqrt_sound hfin hge hhalfEq
                                          hLoSq hHiSq hsLe hx
                                        refine henc (cSqrt x) ?_ ?_
                                        · rw [ite_eq_right (by decide), hmidN, hradN]
                                          exact hsq.2.1
                                        · rw [ite_eq_right (by decide), hmidN, hradN]
                                          exact hsq.2.2
                          · sym =>
                              fsteps
                              · tactic =>
                                  have hdn : diffBV.toInt < 0 :=
                                    BitVec.slt_iff_toInt_lt.mp (by assumption)
                                  have heq : -((-diffBV) >>> 1) = halfBV := (ite_eq_left hdn).symm
                                  dsimp only [diffBV] at heq
                                  have hz0 : (0 : BitVec 64) -
                                      (BitVec.signExtend 64 wa.exp - shBV) =
                                      -(BitVec.signExtend 64 wa.exp - shBV) := BitVec.zero_sub _
                                  rw [BitVec.zero_sub, hz0, heq]; exact hJ2
                              · tactic =>
                                  have hnn : ¬(diffBV.toInt < 0) := fun h =>
                                    Bool.false_ne_true
                                      ((by assumption : diffBV.slt 0#64 = false).symm.trans
                                        (BitVec.slt_iff_toInt_lt.mpr h))
                                  have heq : diffBV >>> 1 = halfBV := (ite_eq_right hnn).symm
                                  dsimp only [diffBV] at heq
                                  rw [heq]; exact hJ2
                    · sym =>
                        fsteps
                        · tactic =>
                            have hodd : (wa.exp.signExtend 64 &&& 1#64) ≠ 0#64 := by assumption
                            have heq : (57#64 : BitVec 64) = shBV := (ite_eq_left hodd).symm
                            simpa [heq] using hJ1
                        · tactic =>
                            have hev : ¬((wa.exp.signExtend 64 &&& 1#64) ≠ 0#64) :=
                              fun h => h (by assumption)
                            have heq : (56#64 : BitVec 64) = shBV := (ite_eq_right hev).symm
                            simpa [heq] using hJ1

#assert_std3 slvs_ball_nonneg_wp
#assert_std3 slvs_ball_from_f64_rad_wp
#assert_std3 slvs_ball_abs_hi_wp
#assert_std3 slvs_div_pow2_ceil_wp
#assert_std3 slvs_ball_inv_wp
#assert_std3 slvs_isqrt_shl_wp
#assert_std3 slvs_ball_sqrt_wp

end LeanQbe.T.Examples.NumOpt.Slvs.Proofs.BallWp
