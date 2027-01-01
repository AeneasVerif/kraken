/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepImport
public import LeanQbe.T.Examples.BRep.Spec.StepImport
public import LeanQbe.T.Examples.BRep.Proofs.StepImportMath
public import LeanQbe.T.Examples.BRep.Proofs.StepImportGraphMath
public import LeanQbe.T.Examples.BRep.Proofs.StepImportWpKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Tier-1 WP Proofs — Exact Pure-GPR Real Parser (`StepImportRealWp.lean`)

100% Tier-1 full functional WP proofs (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`)
for exact ISO 10303-21 real-literal parsing functions `7a, 7b, 7, 8` of `BRep/Src/StepImport.lean`:
* `brep_stepimp_scan_exp_wp` (`7a`)
* `brep_stepimp_scale_s6_wp` (`7b`)
* `brep_stepimp_parse_fixed_s6_into_wp` (`7`)
* `brep_stepimp_parse_fixed_s6_wp` (`8`, EXPORT 1)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.StepImport
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs.StepImpKit
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Call Combinators & Store Helpers -/

public theorem wp_call_stepimp_scan_exp {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aBuf aLen aPos aOut : Arg Val i64} {bufPtr lenBv posBv outPtr : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_scan_exp" brepStepimpScanExpSpec)
    (hLen : lenBv.toNat = raw.length) (hPosLe : posBv.toNat ≤ raw.length)
    (hm : (stepImpSlot64 outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpBufAt bufPtr raw mR)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl) (hO : aOut.val = outPtr := by rfl)
    (hkNone : stepImpScanExpPure raw posBv.toNat = none →
      ∀ m', (stepImpSlot64 outPtr ⋆ R) m' → wp Γ Q X (k (stepImpErr, PUnit.unit)) m')
    (hkSome : ∀ posEnd eVal eneg huge,
      stepImpScanExpPure raw posBv.toNat = some (posEnd, eVal, eneg, huge) →
      ∀ m', (cell64 outPtr (BitVec.ofInt 64 eVal) ⋆ R) m' →
        wp Γ Q X (k ((BitVec.ofNat 64 posEnd <<< (2 : Nat)) |||
          (if huge then 2#64 else 0#64) ||| (if eneg then 1#64 else 0#64), PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepimp_scan_exp" (aBuf, aLen, aPos, aOut, PUnit.unit) k) m := by
  cases hR : stepImpScanExpPure raw posBv.toNat with
  | none =>
    refine ⟨fun res m' => res.1 = stepImpErr ∧ (stepImpSlot64 outPtr ⋆ R) m', X, ?_,
      fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkNone hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpScanExpSpec, vals]; rw [hB, hL, hP, hO]
    refine ⟨raw, R, hLen, hPosLe, hm, hRo, ?_⟩; rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩
  | some tup =>
    rcases tup with ⟨posEnd, eVal, eneg, huge⟩
    refine ⟨fun res m' =>
        res.1 = ((BitVec.ofNat 64 posEnd <<< (2 : Nat)) |||
          (if huge then 2#64 else 0#64) ||| (if eneg then 1#64 else 0#64)) ∧
        (cell64 outPtr (BitVec.ofInt 64 eVal) ⋆ R) m', X, ?_,
      fun (r, _) m' ⟨hr, hm'⟩ => by
        dsimp only at hr; rw [hr]; exact hkSome posEnd eVal eneg huge hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpScanExpSpec, vals]; rw [hB, hL, hP, hO]
    refine ⟨raw, R, hLen, hPosLe, hm, hRo, ?_⟩; rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩

public theorem wp_call_stepimp_scale_s6 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {aSig aSl aRdg aSh : Arg Val i64} {sigBv slBv rdgBv shBv : BitVec 64} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_scale_s6" brepStepimpScaleS6Spec)
    (hSl : slBv.toNat ≤ 18) (hSig : sigBv.toNat < 10 ^ slBv.toNat) (hRdg : rdgBv.toNat ≤ 9)
    (hShL : -(2 ^ 62 : Int) ≤ shBv.toInt) (hShH : shBv.toInt < 2 ^ 62)
    (h1 : aSig.val = sigBv := by rfl) (h2 : aSl.val = slBv := by rfl)
    (h3 : aRdg.val = rdgBv := by rfl) (h4 : aSh.val = shBv := by rfl)
    (hk : wp Γ Q X (k (stepImpOptOffBv (stepImpScaleS6Pure sigBv.toNat slBv.toNat
      rdgBv.toNat shBv.toInt), PUnit.unit)) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepimp_scale_s6" (aSig, aSl, aRdg, aSh, PUnit.unit) k) m := by
  refine ⟨fun res m' => m' = m ∧
      res.1 = stepImpOptOffBv (stepImpScaleS6Pure sigBv.toNat slBv.toNat rdgBv.toNat shBv.toInt),
    X, ?_, fun (r, _) _ ⟨hm', hr⟩ => by dsimp only at hr; subst hm'; rw [hr]; exact hk,
    fun _ _ _ _ hx => hx⟩
  apply hHas _ m _ X; dsimp only [brepStepimpScaleS6Spec, vals]; rw [h1, h2, h3, h4]
  exact ⟨hSl, hSig, hRdg, hShL, hShH, ⟨rfl, rfl⟩⟩

public theorem wp_call_stepimp_parse_fixed_s6_into {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : XPost} {aBuf aLen aPos aOut : Arg Val i64}
    {bufPtr lenBv posBv outPtr : BitVec 64}
    {raw : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hHas : Γ.Has "brep_stepimp_parse_fixed_s6_into" brepStepimpParseFixedS6IntoSpec)
    (hLen : lenBv.toNat = raw.length)
    (hm : (stepImpSlot64 outPtr ⋆ R) m)
    (hRo : ∀ mR, R mR → StepImpBufAt bufPtr raw mR)
    (hB : aBuf.val = bufPtr := by rfl) (hL : aLen.val = lenBv := by rfl)
    (hP : aPos.val = posBv := by rfl) (hO : aOut.val = outPtr := by rfl)
    (hkNone : stepImpParseFixedS6Core raw posBv.toNat = none →
      ∀ m', (stepImpSlot64 outPtr ⋆ R) m' → wp Γ Q X (k (stepImpErr, PUnit.unit)) m')
    (hkSome : ∀ v en, stepImpParseFixedS6Core raw posBv.toNat = some (v, en) →
      ∀ m', (cell64 outPtr (BitVec.ofInt 64 v) ⋆ R) m' →
        wp Γ Q X (k (BitVec.ofNat 64 en, PUnit.unit)) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64])
      "brep_stepimp_parse_fixed_s6_into" (aBuf, aLen, aPos, aOut, PUnit.unit) k) m := by
  cases hR : stepImpParseFixedS6Core raw posBv.toNat with
  | none =>
    refine ⟨fun res m' => res.1 = stepImpErr ∧ (stepImpSlot64 outPtr ⋆ R) m', X, ?_,
      fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkNone hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpParseFixedS6IntoSpec, vals]
    rw [hB, hL, hP, hO]
    refine ⟨raw, R, hLen, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩
  | some ve =>
    rcases ve with ⟨v, en⟩
    refine ⟨fun res m' => res.1 = BitVec.ofNat 64 en ∧ (cell64 outPtr (BitVec.ofInt 64 v) ⋆ R) m',
      X, ?_,
      fun (r, _) m' ⟨hr, hm'⟩ => by dsimp only at hr; rw [hr]; exact hkSome v en hR m' hm',
      fun _ _ _ _ hx => hx⟩
    apply hHas _ m _ X; dsimp only [brepStepimpParseFixedS6IntoSpec, vals]
    rw [hB, hL, hP, hO]
    refine ⟨raw, R, hLen, hm, hRo, ?_⟩
    rw [hR]; exact fun m' hm' => ⟨rfl, hm'⟩

public theorem wp_store_slot64 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {v a : Arg Val i64} {p val : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs}
    (hm : (stepImpSlot64 p ⋆ R) m)
    (hA : a.val = p := by rfl) (hV : v.val = val := by rfl)
    (hk : ∀ m', (cell64 p val ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) v a k) m := by
  obtain ⟨m1, m2, hu, hd, ⟨old, hOld⟩, hR⟩ := sep_iff.mp hm
  have hm' : (cell64 a.val old ⋆ R) m := by
    rw [hA]; exact sep_iff.mpr ⟨m1, m2, hu, hd, hOld, hR⟩
  exact LeanQbe.T.wp_store_cell64 hm' (fun m' hm1 => hk m' (by rwa [hA, hV] at hm1))

public theorem wp_store_reg4 {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {v : Arg Val i32} {a : Arg Val i64} {p : BitVec 64} {val : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hm : (region p 4 ⋆ R) m)
    (hA : a.val = p := by rfl) (hV : v.val = val := by rfl)
    (hk : ∀ m', (stepImpCell32 p val ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i32) v a k) m := by
  rw [region_eq_cell32_slot] at hm
  obtain ⟨m1, m2, hu, hd, ⟨old, hOld⟩, hR⟩ := sep_iff.mp hm
  have hm' : (cell (t := i32) a.val old ⋆ R) m := by
    rw [hA]; exact sep_iff.mpr ⟨m1, m2, hu, hd, hOld, hR⟩
  exact LeanQbe.T.wp_store_cell (t := i32) (by decide) hm'
    (fun m' hm1 => hk m' (by rwa [hA, hV] at hm1))

/-! ## 2. Arithmetic, Bit-Packing & Scanner Helpers -/

private theorem byte_eq_of_sw {raw : List UInt8} {i v : Nat} (hi : i < raw.length)
    (hv : v < 2 ^ 64)
    (h : BitVec.setWidth 64 (raw[i]'hi).toBitVec = BitVec.ofNat 64 v) :
    stepImpByteAt raw i = v := by
  have h1 := congrArg BitVec.toNat h
  rw [si_bv64_byte_load hi, si_bv64_ofNat_toNat hv] at h1; exact h1

private theorem byte_ne_of_sw {raw : List UInt8} {i v : Nat} (hi : i < raw.length)
    (hv : v < 2 ^ 64)
    (h : BitVec.setWidth 64 (raw[i]'hi).toBitVec ≠ BitVec.ofNat 64 v) :
    stepImpByteAt raw i ≠ v := by
  intro heq; apply h; apply BitVec.eq_of_toNat_eq
  rw [si_bv64_byte_load hi, si_bv64_ofNat_toNat hv]; exact heq

private theorem pow10_lt64 {n : Nat} (h : n ≤ 18) : 10 ^ n < 2 ^ 64 := by
  calc 10 ^ n ≤ 10 ^ 18 := Nat.pow_le_pow_right (by decide) h
    _ < 2 ^ 64 := by decide

private theorem pow10_step_bound {sig dg n : Nat} (hSig : sig < 10 ^ n) (hDg : dg ≤ 9) :
    sig * 10 + dg < 10 ^ (n + 1) := by rw [Nat.pow_succ]; omega

private theorem si_bv64_sub_neg_ofInt {x : Int} :
    0 - BitVec.ofInt 64 x = BitVec.ofInt 64 (-x) := by
  rw [show (0 : BitVec 64) = 0#64 from rfl, BitVec.zero_sub, BitVec.ofInt_neg]

private theorem si_bv64_add_ofInt (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add (n := 64) a b).symm

private theorem si_mul10_toNat {x : BitVec 64} (h : x.toNat * 10 < 2 ^ 64) :
    (x * 10).toNat = x.toNat * 10 := by c0_grind

private theorem si_div10_toNat (x : BitVec 64) : (x / 10).toNat = x.toNat / 10 := by
  rw [show (10 : BitVec 64) = 10#64 from rfl, BitVec.toNat_udiv]; rfl

private theorem si_rem10_toNat (x : BitVec 64) :
    (x - (x / 10) * 10).toNat = x.toNat % 10 := by
  have hD := si_div10_toNat x
  have hM : ((x / 10) * 10).toNat = (x.toNat / 10) * 10 := by
    rw [si_mul10_toNat (by rw [hD]; have := x.isLt; omega), hD]
  have hLe : ((x / 10) * 10).toNat ≤ x.toNat := by rw [hM]; omega
  have hSub : (x - (x / 10) * 10).toNat = x.toNat - ((x / 10) * 10).toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hLe)]
  rw [hSub, hM]; omega

private theorem si_lsd_add1 {x : BitVec 64} {n : Nat}
    (hGe : -(n : Int) ≤ x.toInt) (hLe : x.toInt ≤ (n : Int)) (hMax : n ≤ stepImpMaxLen) :
    (x + 1).toInt = x.toInt + 1 := by
  conv => lhs; rw [← BitVec.ofInt_toInt (x := x)]
  rw [show (1 : BitVec 64) = 1#64 from rfl, si_bv64_ofInt_add_one,
    si_bv64_ofInt_toInt (by unfold stepImpMaxLen at hMax; omega)
      (by unfold stepImpMaxLen at hMax; omega)]

private theorem si_lsd_sub1 {x : BitVec 64} {n : Nat}
    (hGe : -(n : Int) ≤ x.toInt) (hLe : x.toInt ≤ (n : Int)) (hMax : n ≤ stepImpMaxLen) :
    (x - 1).toInt = x.toInt - 1 := by
  conv => lhs; rw [← BitVec.ofInt_toInt (x := x)]
  rw [show (1 : BitVec 64) = 1#64 from rfl, si_bv64_ofInt_sub_one,
    si_bv64_ofInt_toInt (by unfold stepImpMaxLen at hMax; omega)
      (by unfold stepImpMaxLen at hMax; omega)]

private theorem si_shift_toInt {lsdE eVal : BitVec 64} {n : Nat}
    (hMax : n ≤ stepImpMaxLen)
    (hL1 : -(n : Int) ≤ lsdE.toInt) (hL2 : lsdE.toInt ≤ (n : Int))
    (hE1 : -(1000000000 : Int) ≤ eVal.toInt) (hE2 : eVal.toInt ≤ 1000000000) :
    (lsdE + eVal + 6).toInt = lsdE.toInt + eVal.toInt + 6 := by
  conv => lhs; rw [← BitVec.ofInt_toInt (x := lsdE), ← BitVec.ofInt_toInt (x := eVal)]
  rw [show (6 : BitVec 64) = BitVec.ofInt 64 6 from rfl, si_bv64_add_ofInt, si_bv64_add_ofInt,
    si_bv64_ofInt_toInt (by unfold stepImpMaxLen at hMax; omega)
      (by unfold stepImpMaxLen at hMax; omega)]

private theorem si_mul10_add_dg {sig dgBv : BitVec 64} {n dg : Nat}
    (hSig : sig.toNat < 10 ^ n) (hn : n < 18)
    (hDgEq : dgBv.toNat = dg) (hDgLe : dg ≤ 9) :
    (sig * 10 + dgBv).toNat = sig.toNat * 10 + dg := by
  have hP := pow10_lt64 (n := n + 1) (by omega)
  have hB := pow10_step_bound hSig hDgLe
  have hM := si_mul10_toNat (x := sig) (by rw [Nat.pow_succ] at hP; omega)
  rw [BitVec.toNat_add, hM, hDgEq, Nat.mod_eq_of_lt (by omega)]

private theorem si_epack_props {posEnd : Nat} {eneg huge : Bool}
    (hPos : posEnd ≤ stepImpMaxLen) :
    let ep : BitVec 64 := (BitVec.ofNat 64 posEnd <<< (2 : Nat)) |||
      (if huge then 2#64 else 0#64) ||| (if eneg then 1#64 else 0#64)
    ep ≠ stepImpErr ∧
    (ep >>> 2) = BitVec.ofNat 64 posEnd ∧
    ((ep >>> 1) &&& 1) = (if huge then 1#64 else 0#64) ∧
    (ep &&& 1) = (if eneg then 1#64 else 0#64) := by
  have hLt : posEnd < 2 ^ 62 := by unfold stepImpMaxLen at hPos; omega
  have hLow : ((if huge then 2#64 else 0#64) ||| (if eneg then 1#64 else 0#64)).toNat < 4 := by
    cases huge <;> cases eneg <;> decide
  have hAssoc : (BitVec.ofNat 64 posEnd <<< (2 : Nat)) |||
      (if huge then 2#64 else 0#64) ||| (if eneg then 1#64 else 0#64) =
      (BitVec.ofNat 64 posEnd <<< (2 : Nat)) |||
        ((if huge then 2#64 else 0#64) ||| (if eneg then 1#64 else 0#64)) :=
    BitVec.or_assoc _ _ _
  dsimp only; rw [hAssoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hE
    have h63 := congrArg (fun x : BitVec 64 => x.getLsbD 63) hE
    have hL : ((BitVec.ofNat 64 posEnd <<< (2 : Nat)) |||
        ((if huge then 2#64 else 0#64) ||| (if eneg then 1#64 else 0#64))).getLsbD 63 = false := by
      rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      have h1 : (BitVec.ofNat 64 posEnd).getLsbD 61 = false := by
        rw [BitVec.getLsbD_ofNat]
        simp [Nat.testBit_lt_two_pow (by unfold stepImpMaxLen at hPos; omega : posEnd < 2 ^ 61)]
      have h2 : ((if huge then 2#64 else 0#64) ||| (if eneg then 1#64 else 0#64)).getLsbD 63 =
        false := by
        cases huge <;> cases eneg <;> decide
      simp only [show ¬ (63 < 2) by decide, show 63 - 2 = 61 from rfl, h1, h2,
        Bool.or_false]; decide
    rw [hL] at h63; cases h63
  · apply BitVec.eq_of_toNat_eq
    have hSh := si_bv64_pack_shr (s := 2) (by decide) (BitVec.ofNat 64 posEnd)
      ((if huge then 2#64 else 0#64) ||| (if eneg then 1#64 else 0#64))
      (by rw [si_bv64_ofNat_toNat (by omega)]; exact hLt) hLow
    exact hSh
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | zero => cases huge <;> cases eneg <;> simp
    | succ i' =>
      rw [BitVec.getLsbD_and]
      have h1 : (1 : BitVec 64).getLsbD (i' + 1) = false := by
        change (1#64 : BitVec 64).getLsbD (i' + 1) = false
        rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_succ]
      rw [h1, Bool.and_false]
      cases huge <;> simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    cases i with
    | zero => cases huge <;> cases eneg <;> simp
    | succ i' =>
      rw [BitVec.getLsbD_and]
      have h1 : (1 : BitVec 64).getLsbD (i' + 1) = false := by
        change (1#64 : BitVec 64).getLsbD (i' + 1) = false
        rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_succ]
      rw [h1, Bool.and_false]
      cases eneg <;> simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]

private theorem scanInt_stop {raw : List UInt8} {st : StepImpRealScan}
    (hStop : st.pos < raw.length →
      ¬ (48 ≤ stepImpByteAt raw st.pos ∧ stepImpByteAt raw st.pos ≤ 57)) :
    stepImpScanIntFuel raw (raw.length - st.pos) st = st := by
  by_cases hLt : st.pos < raw.length
  · have hSub : raw.length - st.pos = (raw.length - (st.pos + 1)) + 1 := by omega
    rw [hSub]; unfold stepImpScanIntFuel
    have hF : (decide (48 ≤ stepImpByteAt raw st.pos) &&
        decide (stepImpByteAt raw st.pos ≤ 57)) = false := by
      have hN := hStop hLt
      by_cases h1 : 48 ≤ stepImpByteAt raw st.pos <;> simp [h1] at hN ⊢; omega
    simp [hLt, hF]
  · rw [show raw.length - st.pos = 0 by omega]; rfl

private theorem scanFrac_stop {raw : List UInt8} {fp : Int} {st : StepImpRealScan}
    (hStop : st.pos < raw.length →
      ¬ (48 ≤ stepImpByteAt raw st.pos ∧ stepImpByteAt raw st.pos ≤ 57)) :
    stepImpScanFracFuel raw (raw.length - st.pos) fp st = st := by
  by_cases hLt : st.pos < raw.length
  · have hSub : raw.length - st.pos = (raw.length - (st.pos + 1)) + 1 := by omega
    rw [hSub]; unfold stepImpScanFracFuel
    have hF : (decide (48 ≤ stepImpByteAt raw st.pos) &&
        decide (stepImpByteAt raw st.pos ≤ 57)) = false := by
      have hN := hStop hLt
      by_cases h1 : 48 ≤ stepImpByteAt raw st.pos <;> simp [h1] at hN ⊢; omega
    simp [hLt, hF]
  · rw [show raw.length - st.pos = 0 by omega]; rfl

private theorem scanExp_stop {raw : List UInt8} {pos ed esc ev : Nat} {huge : Bool}
    (hStop : pos < raw.length → ¬ (48 ≤ stepImpByteAt raw pos ∧ stepImpByteAt raw pos ≤ 57)) :
    stepImpScanExpFuel raw (raw.length - pos) pos ed esc ev huge = (pos, ed, ev, huge) := by
  by_cases hLt : pos < raw.length
  · have hSub : raw.length - pos = (raw.length - (pos + 1)) + 1 := by omega
    rw [hSub]; unfold stepImpScanExpFuel
    have hF : (decide (48 ≤ stepImpByteAt raw pos) &&
        decide (stepImpByteAt raw pos ≤ 57)) = false := by
      have hN := hStop hLt
      by_cases h1 : 48 ≤ stepImpByteAt raw pos <;> simp [h1] at hN ⊢; omega
    simp [hLt, hF]
  · rw [show raw.length - pos = 0 by omega]; rfl

private theorem scanInt_pos_le {raw : List UInt8} :
    ∀ fuel (st : StepImpRealScan), st.pos ≤ raw.length →
      (stepImpScanIntFuel raw fuel st).pos ≤ raw.length
  | 0, _, h => h
  | fuel + 1, st, h =>
    by
    unfold stepImpScanIntFuel
    by_cases h1 : st.pos < raw.length
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (decide (48 ≤ stepImpByteAt raw st.pos) &&
          decide (stepImpByteAt raw st.pos ≤ 57)) = true
      · simp only [h2, ↓reduceIte]
        apply scanInt_pos_le fuel _
        by_cases h3 : (st.sigLen == 0) = true
        · simp only [h3, ↓reduceIte]
          by_cases h4 : (stepImpByteAt raw st.pos - 48 != 0) = true
          · simp only [h4, ↓reduceIte]; omega
          · simp only [h4, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : st.sigLen < 18
          · simp only [h5, ↓reduceIte]; omega
          · simp only [h5, ↓reduceIte]; omega
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact h
    · simp only [h1, ↓reduceIte]; exact h

private theorem scanFrac_pos_le {raw : List UInt8} :
    ∀ fuel (fp : Int) (st : StepImpRealScan), st.pos ≤ raw.length →
      (stepImpScanFracFuel raw fuel fp st).pos ≤ raw.length
  | 0, _, _, h => h
  | fuel + 1, fp, st, h =>
    by
    unfold stepImpScanFracFuel
    by_cases h1 : st.pos < raw.length
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (decide (48 ≤ stepImpByteAt raw st.pos) &&
          decide (stepImpByteAt raw st.pos ≤ 57)) = true
      · simp only [h2, ↓reduceIte]
        apply scanFrac_pos_le fuel _ _
        by_cases h3 : (st.sigLen == 0) = true
        · simp only [h3, ↓reduceIte]
          by_cases h4 : (stepImpByteAt raw st.pos - 48 != 0) = true
          · simp only [h4, ↓reduceIte]; omega
          · simp only [h4, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : st.sigLen < 18
          · simp only [h5, ↓reduceIte]; omega
          · simp only [h5, ↓reduceIte]; omega
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact h
    · simp only [h1, ↓reduceIte]; exact h

private theorem scanExp_bounds {raw : List UInt8} :
    ∀ fuel (pos ed esc ev : Nat) (huge : Bool), pos ≤ raw.length →
      esc ≤ 9 → ev < 10 ^ esc →
      (stepImpScanExpFuel raw fuel pos ed esc ev huge).1 ≤ raw.length ∧
      (stepImpScanExpFuel raw fuel pos ed esc ev huge).2.2.1 < 1000000000
  | 0, _, _, _, _, _, hP, hEsc, hEv =>
    ⟨hP, Nat.lt_of_lt_of_le hEv (Nat.pow_le_pow_right (by decide) hEsc)⟩
  | fuel + 1, pos, ed, esc, ev, huge, hP, hEsc, hEv =>
    by
    unfold stepImpScanExpFuel
    by_cases h1 : pos < raw.length
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (decide (48 ≤ stepImpByteAt raw pos) &&
          decide (stepImpByteAt raw pos ≤ 57)) = true
      · simp only [h2, ↓reduceIte]
        have hDgLe : stepImpByteAt raw pos - 48 ≤ 9 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; omega
        by_cases h3 : (decide (esc > 0) || (stepImpByteAt raw pos - 48 != 0)) = true
        · simp only [h3, ↓reduceIte]
          by_cases h4 : esc < 9
          · simp only [h4, ↓reduceIte]
            exact scanExp_bounds fuel _ _ _ _ _ (by omega) (by omega) (pow10_step_bound hEv hDgLe)
          · simp only [h4, ↓reduceIte]
            exact scanExp_bounds fuel _ _ _ _ _ (by omega) hEsc hEv
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          exact scanExp_bounds fuel _ _ _ _ _ (by omega) hEsc hEv
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hP, Nat.lt_of_lt_of_le hEv (Nat.pow_le_pow_right (by decide) hEsc)⟩
    · simp only [h1, ↓reduceIte]
      exact ⟨hP, Nat.lt_of_lt_of_le hEv (Nat.pow_le_pow_right (by decide) hEsc)⟩

private theorem scanExpPure_bounds {raw : List UInt8} {pos posEnd : Nat} {eVal : Int}
    {eneg huge : Bool}
    (hPos : pos ≤ raw.length) (h : stepImpScanExpPure raw pos = some (posEnd, eVal, eneg, huge)) :
    posEnd ≤ raw.length ∧ -(1000000000 : Int) ≤ eVal ∧ eVal ≤ 1000000000 := by
  unfold stepImpScanExpPure at h
  by_cases hC : (decide (pos < raw.length) &&
      (stepImpByteAt raw pos == 69 || stepImpByteAt raw pos == 101)) = true
  · simp only [hC, ↓reduceIte] at h
    have hLt : pos < raw.length := (Bool.and_eq_true _ _ ▸ hC).1 |> decide_eq_true_eq.mp
    generalize hSE : stepImpScanExpFuel raw _ _ _ _ _ _ = resE at h
    rcases resE with ⟨pe2, ed, ev, hg⟩
    have hB : pe2 ≤ raw.length ∧ ev < 1000000000 := by
      let pe1N : Nat :=
        if pos + 1 < raw.length && stepImpByteAt raw (pos + 1) == 45 then pos + 2
        else if pos + 1 < raw.length && stepImpByteAt raw (pos + 1) == 43 then pos + 2
        else pos + 1
      have hPe1Le : pe1N ≤ raw.length := by
        dsimp only [pe1N]
        by_cases ha : (decide (pos + 1 < raw.length) && (stepImpByteAt raw (pos + 1) == 45)) = true
        · simp only [ha, ↓reduceIte]
          have := (Bool.and_eq_true _ _ ▸ ha).1 |> decide_eq_true_eq.mp; omega
        · simp only [ha, Bool.false_eq_true, ↓reduceIte]
          by_cases hb : (decide (pos + 1 < raw.length) && (stepImpByteAt raw (pos + 1) == 43)) =
            true
          · simp only [hb, ↓reduceIte]
            have := (Bool.and_eq_true _ _ ▸ hb).1 |> decide_eq_true_eq.mp; omega
          · simp only [hb, Bool.false_eq_true, ↓reduceIte]; omega
      have hSE' : stepImpScanExpFuel raw (raw.length - pe1N) pe1N 0 0 0 false =
        (pe2, ed, ev, hg) := by
        dsimp only [pe1N]
        by_cases ha : (decide (pos + 1 < raw.length) && (stepImpByteAt raw (pos + 1) == 45)) = true
        · simp only [ha, ↓reduceIte] at hSE ⊢; exact hSE
        · by_cases hb : (decide (pos + 1 < raw.length) && (stepImpByteAt raw (pos + 1) == 43)) =
            true
          · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hSE ⊢; exact hSE
          · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hSE ⊢; exact hSE
      have hSB := scanExp_bounds (raw := raw) (raw.length - pe1N) pe1N 0 0 0 false hPe1Le
        (by decide) (by decide)
      rw [hSE'] at hSB; exact hSB
    by_cases hed : (ed == 0) = true
    · simp only [hed, ↓reduceIte] at h; cases h
    · simp only [hed, Bool.false_eq_true, ↓reduceIte] at h
      injection h with hEq; injection hEq with h1 h2; injection h2 with h3 _
      subst h1; rw [← h3]
      split <;> omega
  · simp only [hC, Bool.false_eq_true, ↓reduceIte] at h
    injection h with hEq; injection hEq with h1 h2; injection h2 with h3 _
    subst h1; rw [← h3]; omega

private theorem scaleS6Pure_le {sig sigLen rdg : Nat} {shift : Int} {mag : Nat}
    (hSl : sigLen ≤ 18) (hSig : sig < 10 ^ sigLen)
    (h : stepImpScaleS6Pure sig sigLen rdg shift = some mag) :
    mag ≤ stepImpMaxS6 := by
  unfold stepImpScaleS6Pure at h
  by_cases hP : shift > 0
  · simp only [hP, ↓reduceIte] at h
    by_cases hBad : (sigLen == 18 || decide (shift > 18)) = true
    · simp [hBad] at h
    · simp only [hBad, Bool.false_eq_true, ↓reduceIte] at h
      have hM : ∀ k s, s ≤ stepImpMaxS6 → stepImpMulPow10Checked s k = some mag →
          mag ≤ stepImpMaxS6 := by
        intro k; induction k with
        | zero => intro s hs he; injection he with hEq; rw [← hEq]; exact hs
        | succ k' ih =>
          intro s _ he; unfold stepImpMulPow10Checked at he
          split at he
          · cases he
          · rename_i hOk; exact ih _ (by unfold stepImpMaxS6 stepImpMaxS6Div10 at *; omega) he
      have hSl17 : sigLen ≤ 17 := by
        have hNe : sigLen ≠ 18 := by intro heq; apply hBad; simp [heq]
        omega
      have hS17 : sig ≤ stepImpMaxS6 := by
        have := Nat.lt_of_lt_of_le hSig (Nat.pow_le_pow_right (by decide) hSl17)
        unfold stepImpMaxS6; omega
      exact hM _ _ hS17 h
  · simp only [hP, ↓reduceIte] at h
    by_cases hZ : (shift == 0) = true
    · simp only [hZ, ↓reduceIte] at h
      by_cases hR : rdg ≥ 5
      · simp only [hR, ↓reduceIte] at h
        by_cases hG : sig ≥ stepImpMaxS6
        · simp [hG] at h
        · simp only [hG, ↓reduceIte] at h; injection h with hEq; omega
      · simp only [hR, ↓reduceIte] at h; injection h with hEq
        have := Nat.lt_of_lt_of_le hSig (Nat.pow_le_pow_right (by decide) hSl)
        unfold stepImpMaxS6; omega
    · simp only [hZ, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h19 : (-shift).toNat ≥ 19
      · simp only [h19, ↓reduceIte] at h; injection h with hEq; unfold stepImpMaxS6; omega
      · simp only [h19, ↓reduceIte] at h; injection h with hEq
        have hDivLe : ∀ k s, stepImpDivPow10 s k ≤ s := by
          intro k; induction k with
          | zero => intro s; exact Nat.le_refl _
          | succ k' ih => intro s; exact Nat.le_trans (ih _) (Nat.div_le_self _ _)
        have hS := Nat.lt_of_lt_of_le hSig (Nat.pow_le_pow_right (by decide) hSl)
        have hD := hDivLe ((-shift).toNat - 1) sig
        rw [← hEq]; unfold stepImpMaxS6; split <;> omega

private def siRefFrac (raw : List UInt8) (st1 : StepImpRealScan) : StepImpRealScan :=
  if st1.pos < raw.length && stepImpByteAt raw st1.pos == 46 then
    stepImpScanFracFuel raw (raw.length - (st1.pos + 1)) 0 { st1 with pos := st1.pos + 1 }
  else st1

private def siRefAfterSign (raw : List UInt8) (neg : Bool) (pos1 : Nat) : Option (Int × Nat) :=
  let st1 := stepImpScanIntFuel raw (raw.length - pos1)
    { pos := pos1, intDigits := 0, sig := 0, sigLen := 0, roundDg := 0, extra := 0, lsdExp := 0 }
  if st1.intDigits == 0 then none
  else
    let st2 := siRefFrac raw st1
    match stepImpScanExpPure raw st2.pos with
    | none => none
    | some (posEnd, eVal, eneg, huge) =>
      if st2.sigLen == 0 then some (0, posEnd)
      else if huge then if eneg then some (0, posEnd) else none
      else
        match stepImpScaleS6Pure st2.sig st2.sigLen st2.roundDg (st2.lsdExp + eVal + 6) with
        | none => none
        | some mag =>
          some (if neg && mag != 0 then -(mag : Int) else (mag : Int), posEnd)

private theorem parseFixedS6Core_eq_afterSign {raw : List UInt8} {pos0 : Nat}
    (hLt : pos0 < raw.length) :
    stepImpParseFixedS6Core raw pos0 =
      siRefAfterSign raw (stepImpByteAt raw pos0 == 45)
        (if stepImpByteAt raw pos0 == 45 then pos0 + 1
         else if stepImpByteAt raw pos0 == 43 then pos0 + 1
         else pos0) := by
  unfold stepImpParseFixedS6Core siRefAfterSign siRefFrac stepImpScanExpPure stepImpScaleS6Pure
  have hNotGe : ¬ (pos0 ≥ raw.length) := by omega
  simp only [hNotGe, ↓reduceIte]
  by_cases h45 : (stepImpByteAt raw pos0 == 45) = true
  · simp only [h45, ↓reduceIte]; rfl
  · by_cases h43 : (stepImpByteAt raw pos0 == 43) = true
    · simp only [h45, h43, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [h45, h43, Bool.false_eq_true, ↓reduceIte]; rfl

public theorem stepImp_parse_fixed_s6_core_end_le {raw : List UInt8} {pos0 : Nat}
    {v : Int} {en : Nat}
    (h : stepImpParseFixedS6Core raw pos0 = some (v, en)) :
    en ≤ raw.length := by
  by_cases hLt : pos0 < raw.length
  · rw [parseFixedS6Core_eq_afterSign hLt] at h
    unfold siRefAfterSign at h; dsimp only at h
    generalize hS1 : stepImpScanIntFuel raw _ _ = st1 at h
    have h1 : st1.pos ≤ raw.length := by
      rw [← hS1]; apply scanInt_pos_le
      by_cases h45 : (stepImpByteAt raw pos0 == 45) = true
      · simp only [h45, ↓reduceIte]; omega
      · by_cases h43 : (stepImpByteAt raw pos0 == 43) = true
        · simp only [h45, h43, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [h45, h43, Bool.false_eq_true, ↓reduceIte]; omega
    by_cases hId0 : (st1.intDigits == 0) = true
    · simp only [hId0, ↓reduceIte] at h; cases h
    · simp only [hId0, Bool.false_eq_true, ↓reduceIte] at h
      have h2 : (siRefFrac raw st1).pos ≤ raw.length := by
        unfold siRefFrac
        by_cases hD : (decide (st1.pos < raw.length) && (stepImpByteAt raw st1.pos == 46)) = true
        · simp only [hD, ↓reduceIte]; apply scanFrac_pos_le; dsimp only
          have := (Bool.and_eq_true _ _ ▸ hD).1 |> decide_eq_true_eq.mp; omega
        · simp only [hD, Bool.false_eq_true, ↓reduceIte]; exact h1
      cases hE : stepImpScanExpPure raw (siRefFrac raw st1).pos with
      | none => rw [hE] at h; cases h
      | some tup =>
        rcases tup with ⟨posEnd, eVal, eneg, huge⟩
        rw [hE] at h; dsimp only at h
        have hPE := (scanExpPure_bounds h2 hE).1
        by_cases hZ : ((siRefFrac raw st1).sigLen == 0) = true
        · simp only [hZ, ↓reduceIte] at h
          injection h with hEq; injection hEq with _ hEn; rw [← hEn]; exact hPE
        · simp only [hZ, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hHg : huge = true
          · simp only [hHg, ↓reduceIte] at h
            by_cases hNg : eneg = true
            · simp only [hNg, ↓reduceIte] at h
              injection h with hEq; injection hEq with _ hEn; rw [← hEn]; exact hPE
            · simp only [hNg, Bool.false_eq_true, ↓reduceIte] at h; cases h
          · simp only [hHg, Bool.false_eq_true, ↓reduceIte] at h
            cases hM : stepImpScaleS6Pure (siRefFrac raw st1).sig (siRefFrac raw st1).sigLen
                (siRefFrac raw st1).roundDg ((siRefFrac raw st1).lsdExp + eVal + 6) with
            | none => rw [hM] at h; cases h
            | some mag =>
              rw [hM] at h; dsimp only at h
              injection h with hEq; injection hEq with _ hEn; rw [← hEn]; exact hPE
  · unfold stepImpParseFixedS6Core at h
    simp only [show pos0 ≥ raw.length by omega, ↓reduceIte] at h; cases h

private theorem mulPow10_step {sig k : Nat} (hOk : ¬ (sig > stepImpMaxS6Div10)) :
    stepImpMulPow10Checked sig (k + 1) = stepImpMulPow10Checked (sig * 10) k := by
  conv => lhs; unfold stepImpMulPow10Checked
  simp only [hOk, ↓reduceIte]

private theorem mulPow10_overflow {sig k : Nat} (hBad : sig > stepImpMaxS6Div10) :
    stepImpMulPow10Checked sig (k + 1) = none := by
  conv => lhs; unfold stepImpMulPow10Checked
  simp only [hBad, ↓reduceIte]

private def SiIntInv (raw : List UInt8) (st1Ref : StepImpRealScan) (m : Mem 64)
    (p intD sig sigL rdg ext lsdE d1 : BitVec 64) (ml : Mem 64) : Prop :=
  ml = m ∧ p.toNat ≤ raw.length ∧ intD.toNat ≤ p.toNat ∧
  sigL.toNat ≤ 18 ∧ sig.toNat < 10 ^ sigL.toNat ∧
  rdg.toNat ≤ 9 ∧ ext.toNat ≤ p.toNat ∧
  0 ≤ lsdE.toInt ∧ lsdE.toInt ≤ (p.toNat : Int) ∧ (d1 = 0 ∨ d1 = 1) ∧
  (let st : StepImpRealScan :=
     { pos := p.toNat, intDigits := intD.toNat, sig := sig.toNat,
       sigLen := sigL.toNat, roundDg := rdg.toNat, extra := ext.toNat,
       lsdExp := lsdE.toInt }
   (d1 = 0 → st1Ref = stepImpScanIntFuel raw (raw.length - p.toNat) st) ∧
   (d1 = 1 → st1Ref = st))

private def SiFracInv (raw : List UInt8) (id0 : Nat) (st2Ref : StepImpRealScan) (m : Mem 64)
    (p sig sigL rdg ext lsdE fp d2 : BitVec 64) (ml : Mem 64) : Prop :=
  ml = m ∧ p.toNat ≤ raw.length ∧
  0 ≤ fp.toInt ∧ fp.toInt ≤ (p.toNat : Int) ∧
  sigL.toNat ≤ 18 ∧ sig.toNat < 10 ^ sigL.toNat ∧
  rdg.toNat ≤ 9 ∧ ext.toNat ≤ p.toNat ∧
  -(p.toNat : Int) ≤ lsdE.toInt ∧ lsdE.toInt ≤ (raw.length : Int) ∧ (d2 = 0 ∨ d2 = 1) ∧
  (let st : StepImpRealScan :=
     { pos := p.toNat, intDigits := id0, sig := sig.toNat,
       sigLen := sigL.toNat, roundDg := rdg.toNat, extra := ext.toNat,
       lsdExp := lsdE.toInt }
   (d2 = 0 → st2Ref = stepImpScanFracFuel raw (raw.length - p.toNat) fp.toInt st) ∧
   (d2 = 1 → st2Ref = st))

private def SiExpInv (raw : List UInt8) (eRes : Nat × Nat × Nat × Bool) (m : Mem 64)
    (pe ed esc ev hg d3 : BitVec 64) (ml : Mem 64) : Prop :=
  ml = m ∧ pe.toNat ≤ raw.length ∧ ed.toNat ≤ pe.toNat ∧ esc.toNat ≤ 9 ∧
  ev.toNat < 10 ^ esc.toNat ∧ (hg = 0 ∨ hg = 1) ∧ (d3 = 0 ∨ d3 = 1) ∧
  (d3 = 0 → eRes = stepImpScanExpFuel raw (raw.length - pe.toNat) pe.toNat ed.toNat
    esc.toNat ev.toNat (hg == 1)) ∧
  (d3 = 1 → eRes = (pe.toNat, ed.toNat, ev.toNat, hg == 1))

private theorem siIntInv_step_stop {raw : List UInt8} {st1Ref : StepImpRealScan} {m : Mem 64}
    {p intD sig sigL rdg ext lsdE d1 : BitVec 64}
    (hInv : SiIntInv raw st1Ref m p intD sig sigL rdg ext lsdE d1 m) (hd0 : d1 = 0)
    (hNot : ¬ (48 ≤ stepImpByteAt raw p.toNat ∧ stepImpByteAt raw p.toNat ≤ 57)) :
    SiIntInv raw st1Ref m p intD sig sigL rdg ext lsdE 1 m := by
  rcases hInv with ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, _, hE0, _⟩
  exact ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8, Or.inr rfl,
    fun h => absurd h (by decide),
    fun _ => by
      rw [hE0 hd0]
      let st : StepImpRealScan :=
        { pos := p.toNat, intDigits := intD.toNat, sig := sig.toNat,
          sigLen := sigL.toNat, roundDg := rdg.toNat, extra := ext.toNat, lsdExp := lsdE.toInt }
      exact scanInt_stop (st := st) (fun _ => hNot)⟩

private theorem siIntInv_step_dig {raw : List UInt8} {st1Ref : StepImpRealScan} {m : Mem 64}
    {p intD sig sigL rdg ext lsdE d1 dgBv : BitVec 64}
    (hMax : raw.length ≤ stepImpMaxLen)
    (hInv : SiIntInv raw st1Ref m p intD sig sigL rdg ext lsdE d1 m)
    (hd0 : d1 = 0) (hLt : p.toNat < raw.length)
    (hDig : 48 ≤ stepImpByteAt raw p.toNat ∧ stepImpByteAt raw p.toNat ≤ 57)
    (hDgEq : dgBv.toNat = stepImpByteAt raw p.toNat - 48) :
    (sigL = 0 → dgBv ≠ 0 →
      SiIntInv raw st1Ref m (p + 1) (intD + 1) dgBv 1 rdg ext 0 d1 m) ∧
    (sigL = 0 → dgBv = 0 →
      SiIntInv raw st1Ref m (p + 1) (intD + 1) sig sigL rdg ext lsdE d1 m) ∧
    (sigL ≠ 0 → sigL.toNat < 18 →
      SiIntInv raw st1Ref m (p + 1) (intD + 1) (sig * 10 + dgBv) (sigL + 1) rdg ext lsdE d1 m) ∧
    (sigL ≠ 0 → ¬ (sigL.toNat < 18) → ext = 0 →
      SiIntInv raw st1Ref m (p + 1) (intD + 1) sig sigL dgBv (ext + 1) (lsdE + 1) d1 m) ∧
    (sigL ≠ 0 → ¬ (sigL.toNat < 18) → ext ≠ 0 →
      SiIntInv raw st1Ref m (p + 1) (intD + 1) sig sigL rdg (ext + 1) (lsdE + 1) d1 m) := by
  have hLt64 := si_maxLen_lt
  rcases hInv with ⟨_, hLe, hIdLe, hSlLe, hSigLt, hRdgLe, hExtLe, hLsdGe, hLsdLe, _, hE0, _⟩
  have hpp1 := si_bv64_add1 (x := p) (by omega)
  have hid1 := si_bv64_add1 (x := intD) (by omega)
  have hSub : raw.length - p.toNat = (raw.length - (p.toNat + 1)) + 1 := by omega
  have hDgLe : stepImpByteAt raw p.toNat - 48 ≤ 9 := by omega
  have hUnf : st1Ref = stepImpScanIntFuel raw (raw.length - (p.toNat + 1))
      (if sigL.toNat == 0 then
         if stepImpByteAt raw p.toNat - 48 != 0 then
           { pos := p.toNat + 1, intDigits := intD.toNat + 1,
             sig := stepImpByteAt raw p.toNat - 48, sigLen := 1,
             roundDg := rdg.toNat, extra := ext.toNat, lsdExp := 0 }
         else
           { pos := p.toNat + 1, intDigits := intD.toNat + 1,
             sig := sig.toNat, sigLen := sigL.toNat,
             roundDg := rdg.toNat, extra := ext.toNat, lsdExp := lsdE.toInt }
       else if sigL.toNat < 18 then
         { pos := p.toNat + 1, intDigits := intD.toNat + 1,
           sig := sig.toNat * 10 + (stepImpByteAt raw p.toNat - 48), sigLen := sigL.toNat + 1,
           roundDg := rdg.toNat, extra := ext.toNat, lsdExp := lsdE.toInt }
       else
         { pos := p.toNat + 1, intDigits := intD.toNat + 1,
           sig := sig.toNat, sigLen := sigL.toNat,
           roundDg := if ext.toNat == 0 then stepImpByteAt raw p.toNat - 48 else rdg.toNat,
           extra := ext.toNat + 1, lsdExp := lsdE.toInt + 1 }) := by
    rw [hE0 hd0, hSub]; conv => lhs; unfold stepImpScanIntFuel
    simp [hLt, hDig.1, hDig.2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hSl0 hDgNe
    have hDgNeN : stepImpByteAt raw p.toNat - 48 ≠ 0 := by rw [← hDgEq]; c0_grind
    refine ⟨rfl, by rw [hpp1]; omega, by rw [hpp1, hid1]; omega, by decide,
      by change dgBv.toNat < 10 ^ 1; rw [hDgEq]; omega, hRdgLe, by rw [hpp1]; omega,
      by decide, by rw [hpp1]; change (0 : Int) ≤ _; omega, Or.inl hd0,
      fun _ => by rw [hUnf, hpp1, hid1, hDgEq, hSl0]; simp [hDgNeN],
      fun h => by rw [hd0] at h; exact absurd h (by decide)⟩
  · intro hSl0 hDg0
    have hDg0N : stepImpByteAt raw p.toNat - 48 = 0 := by rw [← hDgEq, hDg0]; rfl
    refine ⟨rfl, by rw [hpp1]; omega, by rw [hpp1, hid1]; omega, hSlLe, hSigLt,
      hRdgLe, by rw [hpp1]; omega, hLsdGe, by rw [hpp1]; omega, Or.inl hd0,
      fun _ => by rw [hUnf, hpp1, hid1, hSl0]; simp [hDg0N],
      fun h => by rw [hd0] at h; exact absurd h (by decide)⟩
  · intro hSlNe hSlLt
    have hSlNeN : sigL.toNat ≠ 0 := by intro h; apply hSlNe; exact BitVec.eq_of_toNat_eq h
    have hMul := si_mul10_add_dg hSigLt hSlLt hDgEq hDgLe
    have hSl1 := si_bv64_add1 (x := sigL) (by omega)
    refine ⟨rfl, by rw [hpp1]; omega, by rw [hpp1, hid1]; omega, by rw [hSl1]; omega,
      by rw [hMul, hSl1]; exact pow10_step_bound hSigLt hDgLe, hRdgLe, by rw [hpp1]; omega,
      hLsdGe, by rw [hpp1]; omega, Or.inl hd0,
      fun _ => by rw [hUnf, hpp1, hid1, hMul, hSl1]; simp [hSlNeN, hSlLt],
      fun h => by rw [hd0] at h; exact absurd h (by decide)⟩
  · intro _ _ hExt0
    have hSl18 : sigL.toNat = 18 := by omega
    have hExt1 := si_bv64_add1 (x := ext) (by omega)
    have hLsd1 := si_lsd_add1 (x := lsdE) (n := raw.length) (by omega) (by omega) hMax
    refine ⟨rfl, by rw [hpp1]; omega, by rw [hpp1, hid1]; omega, hSlLe, hSigLt,
      by rw [hDgEq]; exact hDgLe, by rw [hpp1, hExt1]; omega, by rw [hLsd1]; omega,
      by rw [hpp1, hLsd1]; omega, Or.inl hd0,
      fun _ => by rw [hUnf, hpp1, hid1, hDgEq, hExt1, hLsd1, hExt0]; simp [hSl18],
      fun h => by rw [hd0] at h; exact absurd h (by decide)⟩
  · intro _ _ hExtNe
    have hSl18 : sigL.toNat = 18 := by omega
    have hExtNeN : ext.toNat ≠ 0 := by intro h; apply hExtNe; exact BitVec.eq_of_toNat_eq h
    have hExt1 := si_bv64_add1 (x := ext) (by omega)
    have hLsd1 := si_lsd_add1 (x := lsdE) (n := raw.length) (by omega) (by omega) hMax
    refine ⟨rfl, by rw [hpp1]; omega, by rw [hpp1, hid1]; omega, hSlLe, hSigLt,
      hRdgLe, by rw [hpp1, hExt1]; omega, by rw [hLsd1]; omega,
      by rw [hpp1, hLsd1]; omega, Or.inl hd0,
      fun _ => by rw [hUnf, hpp1, hid1, hExt1, hLsd1]; simp [hSl18, hExtNeN],
      fun h => by rw [hd0] at h; exact absurd h (by decide)⟩

private theorem siFracInv_step_stop {raw : List UInt8} {id0 : Nat} {st2Ref : StepImpRealScan}
    {m : Mem 64} {p sig sigL rdg ext lsdE fp d2 : BitVec 64}
    (hInv : SiFracInv raw id0 st2Ref m p sig sigL rdg ext lsdE fp d2 m) (hd0 : d2 = 0)
    (hNot : ¬ (48 ≤ stepImpByteAt raw p.toNat ∧ stepImpByteAt raw p.toNat ≤ 57)) :
    SiFracInv raw id0 st2Ref m p sig sigL rdg ext lsdE fp 1 m := by
  rcases hInv with ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, hE0, _⟩
  exact ⟨rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, Or.inr rfl,
    fun h => absurd h (by decide),
    fun _ => by
      rw [hE0 hd0]
      let st : StepImpRealScan :=
        { pos := p.toNat, intDigits := id0, sig := sig.toNat,
          sigLen := sigL.toNat, roundDg := rdg.toNat, extra := ext.toNat, lsdExp := lsdE.toInt }
      exact scanFrac_stop (st := st) (fun _ => hNot)⟩

private theorem siFracInv_step_dig {raw : List UInt8} {id0 : Nat} {st2Ref : StepImpRealScan}
    {m : Mem 64} {p sig sigL rdg ext lsdE fp d2 dgBv : BitVec 64}
    (hMax : raw.length ≤ stepImpMaxLen)
    (hInv : SiFracInv raw id0 st2Ref m p sig sigL rdg ext lsdE fp d2 m)
    (hd0 : d2 = 0) (hLt : p.toNat < raw.length)
    (hDig : 48 ≤ stepImpByteAt raw p.toNat ∧ stepImpByteAt raw p.toNat ≤ 57)
    (hDgEq : dgBv.toNat = stepImpByteAt raw p.toNat - 48) :
    (sigL = 0 → dgBv ≠ 0 →
      SiFracInv raw id0 st2Ref m (p + 1) dgBv 1 rdg ext (0 - (fp + 1)) (fp + 1) d2 m) ∧
    (sigL = 0 → dgBv = 0 →
      SiFracInv raw id0 st2Ref m (p + 1) sig sigL rdg ext lsdE (fp + 1) d2 m) ∧
    (sigL ≠ 0 → sigL.toNat < 18 →
      SiFracInv raw id0 st2Ref m (p + 1) (sig * 10 + dgBv) (sigL + 1) rdg ext (lsdE - 1)
        (fp + 1) d2 m) ∧
    (sigL ≠ 0 → ¬ (sigL.toNat < 18) → ext = 0 →
      SiFracInv raw id0 st2Ref m (p + 1) sig sigL dgBv (ext + 1) lsdE (fp + 1) d2 m) ∧
    (sigL ≠ 0 → ¬ (sigL.toNat < 18) → ext ≠ 0 →
      SiFracInv raw id0 st2Ref m (p + 1) sig sigL rdg (ext + 1) lsdE (fp + 1) d2 m) := by
  have hLt64 := si_maxLen_lt
  rcases hInv with ⟨_, hLe, hFpGe, hFpLe, hSlLe, hSigLt, hRdgLe, hExtLe, hLsdGe, hLsdLe, _, hE0, _⟩
  have hpp1 := si_bv64_add1 (x := p) (by omega)
  have hFp1 := si_lsd_add1 (x := fp) (n := raw.length) (by omega) (by omega) hMax
  have hSub : raw.length - p.toNat = (raw.length - (p.toNat + 1)) + 1 := by omega
  have hDgLe : stepImpByteAt raw p.toNat - 48 ≤ 9 := by omega
  have hUnf : st2Ref = stepImpScanFracFuel raw (raw.length - (p.toNat + 1)) (fp.toInt + 1)
      (if sigL.toNat == 0 then
         if stepImpByteAt raw p.toNat - 48 != 0 then
           { pos := p.toNat + 1, intDigits := id0, sig := stepImpByteAt raw p.toNat - 48,
             sigLen := 1, roundDg := rdg.toNat, extra := ext.toNat, lsdExp := -(fp.toInt + 1) }
         else
           { pos := p.toNat + 1, intDigits := id0, sig := sig.toNat, sigLen := sigL.toNat,
             roundDg := rdg.toNat, extra := ext.toNat, lsdExp := lsdE.toInt }
       else if sigL.toNat < 18 then
         { pos := p.toNat + 1, intDigits := id0,
           sig := sig.toNat * 10 + (stepImpByteAt raw p.toNat - 48), sigLen := sigL.toNat + 1,
           roundDg := rdg.toNat, extra := ext.toNat, lsdExp := lsdE.toInt - 1 }
       else
         { pos := p.toNat + 1, intDigits := id0, sig := sig.toNat, sigLen := sigL.toNat,
           roundDg := if ext.toNat == 0 then stepImpByteAt raw p.toNat - 48 else rdg.toNat,
           extra := ext.toNat + 1, lsdExp := lsdE.toInt }) := by
    rw [hE0 hd0, hSub]; conv => lhs; unfold stepImpScanFracFuel
    simp [hLt, hDig.1, hDig.2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hSl0 hDgNe
    have hDgNeN : stepImpByteAt raw p.toNat - 48 ≠ 0 := by rw [← hDgEq]; c0_grind
    have hNegFp : (0 - (fp + 1)).toInt = -(fp.toInt + 1) := by
      have hE : fp + 1 = BitVec.ofInt 64 (fp.toInt + 1) := by rw [← hFp1, BitVec.ofInt_toInt]
      rw [hE, si_bv64_sub_neg_ofInt,
        si_bv64_ofInt_toInt (by unfold stepImpMaxLen at hMax; omega) (by omega)]
    refine ⟨rfl, by rw [hpp1]; omega, by rw [hFp1]; omega, by rw [hpp1, hFp1]; omega,
      by decide, by change dgBv.toNat < 10 ^ 1; rw [hDgEq]; omega, hRdgLe, by rw [hpp1]; omega,
      by rw [hpp1, hNegFp]; omega, by rw [hNegFp]; omega, Or.inl hd0,
      fun _ => by rw [hUnf, hpp1, hFp1, hDgEq, hNegFp, hSl0]; simp [hDgNeN],
      fun h => by rw [hd0] at h; exact absurd h (by decide)⟩
  · intro hSl0 hDg0
    have hDg0N : stepImpByteAt raw p.toNat - 48 = 0 := by rw [← hDgEq, hDg0]; rfl
    refine ⟨rfl, by rw [hpp1]; omega, by rw [hFp1]; omega, by rw [hpp1, hFp1]; omega,
      hSlLe, hSigLt, hRdgLe, by rw [hpp1]; omega, by rw [hpp1]; omega, hLsdLe, Or.inl hd0,
      fun _ => by rw [hUnf, hpp1, hFp1, hSl0]; simp [hDg0N],
      fun h => by rw [hd0] at h; exact absurd h (by decide)⟩
  · intro hSlNe hSlLt
    have hSlNeN : sigL.toNat ≠ 0 := by intro h; apply hSlNe; exact BitVec.eq_of_toNat_eq h
    have hMul := si_mul10_add_dg hSigLt hSlLt hDgEq hDgLe
    have hSl1 := si_bv64_add1 (x := sigL) (by omega)
    have hLsdSub := si_lsd_sub1 (x := lsdE) (n := raw.length) (by omega) (by omega) hMax
    refine ⟨rfl, by rw [hpp1]; omega, by rw [hFp1]; omega, by rw [hpp1, hFp1]; omega,
      by rw [hSl1]; omega, by rw [hMul, hSl1]; exact pow10_step_bound hSigLt hDgLe,
      hRdgLe, by rw [hpp1]; omega, by rw [hpp1, hLsdSub]; omega, by rw [hLsdSub]; omega,
      Or.inl hd0,
      fun _ => by rw [hUnf, hpp1, hFp1, hMul, hSl1, hLsdSub]; simp [hSlNeN, hSlLt],
      fun h => by rw [hd0] at h; exact absurd h (by decide)⟩
  · intro _ _ hExt0
    have hSl18 : sigL.toNat = 18 := by omega
    have hExt1 := si_bv64_add1 (x := ext) (by omega)
    refine ⟨rfl, by rw [hpp1]; omega, by rw [hFp1]; omega, by rw [hpp1, hFp1]; omega,
      hSlLe, hSigLt, by rw [hDgEq]; exact hDgLe, by rw [hpp1, hExt1]; omega,
      by rw [hpp1]; omega, hLsdLe, Or.inl hd0,
      fun _ => by rw [hUnf, hpp1, hFp1, hDgEq, hExt1, hExt0]; simp [hSl18],
      fun h => by rw [hd0] at h; exact absurd h (by decide)⟩
  · intro _ _ hExtNe
    have hSl18 : sigL.toNat = 18 := by omega
    have hExtNeN : ext.toNat ≠ 0 := by intro h; apply hExtNe; exact BitVec.eq_of_toNat_eq h
    have hExt1 := si_bv64_add1 (x := ext) (by omega)
    refine ⟨rfl, by rw [hpp1]; omega, by rw [hFp1]; omega, by rw [hpp1, hFp1]; omega,
      hSlLe, hSigLt, hRdgLe, by rw [hpp1, hExt1]; omega, by rw [hpp1]; omega, hLsdLe, Or.inl hd0,
      fun _ => by rw [hUnf, hpp1, hFp1, hExt1]; simp [hSl18, hExtNeN],
      fun h => by rw [hd0] at h; exact absurd h (by decide)⟩

private theorem siExpInv_step_stop {raw : List UInt8} {eRes : Nat × Nat × Nat × Bool}
    {m : Mem 64} {pe ed esc ev hg d3 : BitVec 64}
    (hInv : SiExpInv raw eRes m pe ed esc ev hg d3 m) (hd0 : d3 = 0)
    (hNot : ¬ (48 ≤ stepImpByteAt raw pe.toNat ∧ stepImpByteAt raw pe.toNat ≤ 57)) :
    SiExpInv raw eRes m pe ed esc ev hg 1 m := by
  rcases hInv with ⟨_, h1, h2, h3, h4, h5, _, hE0, _⟩
  exact ⟨rfl, h1, h2, h3, h4, h5, Or.inr rfl, fun h => absurd h (by decide),
    fun _ => by rw [hE0 hd0]; apply scanExp_stop; intro _; exact hNot⟩

private theorem siExpInv_step_dig {raw : List UInt8} {eRes : Nat × Nat × Nat × Bool}
    {m : Mem 64} {pe ed esc ev hg d3 dgBv : BitVec 64}
    (hMax : raw.length ≤ stepImpMaxLen)
    (hInv : SiExpInv raw eRes m pe ed esc ev hg d3 m)
    (hd0 : d3 = 0) (hLt : pe.toNat < raw.length)
    (hDig : 48 ≤ stepImpByteAt raw pe.toNat ∧ stepImpByteAt raw pe.toNat ≤ 57)
    (hDgEq : dgBv.toNat = stepImpByteAt raw pe.toNat - 48) :
    ((esc.toNat > 0 ∨ dgBv ≠ 0) → esc.toNat < 9 →
      SiExpInv raw eRes m (pe + 1) (ed + 1) (esc + 1) (ev * 10 + dgBv) hg d3 m) ∧
    ((esc.toNat > 0 ∨ dgBv ≠ 0) → ¬ (esc.toNat < 9) →
      SiExpInv raw eRes m (pe + 1) (ed + 1) esc ev 1 d3 m) ∧
    (esc.toNat = 0 → dgBv = 0 →
      SiExpInv raw eRes m (pe + 1) (ed + 1) esc ev hg d3 m) := by
  have hLt64 := si_maxLen_lt
  rcases hInv with ⟨_, hPeLe, hEdLe, hEscLe, hEvLt, hHgB, _, hE0, _⟩
  have hpep1 := si_bv64_add1 (x := pe) (by omega)
  have hed1 := si_bv64_add1 (x := ed) (by omega)
  have hSub : raw.length - pe.toNat = (raw.length - (pe.toNat + 1)) + 1 := by omega
  have hDgLe : stepImpByteAt raw pe.toNat - 48 ≤ 9 := by omega
  have hUnf : eRes =
      if esc.toNat > 0 || (stepImpByteAt raw pe.toNat - 48 != 0) then
        if esc.toNat < 9 then
          stepImpScanExpFuel raw (raw.length - (pe.toNat + 1)) (pe.toNat + 1) (ed.toNat + 1)
            (esc.toNat + 1) (ev.toNat * 10 + (stepImpByteAt raw pe.toNat - 48)) (hg == 1)
        else
          stepImpScanExpFuel raw (raw.length - (pe.toNat + 1)) (pe.toNat + 1) (ed.toNat + 1)
            esc.toNat ev.toNat true
      else
        stepImpScanExpFuel raw (raw.length - (pe.toNat + 1)) (pe.toNat + 1) (ed.toNat + 1)
          esc.toNat ev.toNat (hg == 1) := by
    rw [hE0 hd0, hSub]; conv => lhs; unfold stepImpScanExpFuel
    simp [hLt, hDig.1, hDig.2]
  refine ⟨?_, ?_, ?_⟩
  · intro hAct hEscLt
    have hActB : (decide (esc.toNat > 0) || (stepImpByteAt raw pe.toNat - 48 != 0)) = true := by
      rcases hAct with h | h
      · simp [h]
      · have hN : stepImpByteAt raw pe.toNat - 48 ≠ 0 := by rw [← hDgEq]; c0_grind
        simp [hN]
    have hEsc1 := si_bv64_add1 (x := esc) (by omega)
    have hMul := si_mul10_add_dg hEvLt (by omega) hDgEq hDgLe
    refine ⟨rfl, by rw [hpep1]; omega, by rw [hpep1, hed1]; omega, by rw [hEsc1]; omega,
      by rw [hMul, hEsc1]; exact pow10_step_bound hEvLt hDgLe, hHgB, Or.inl hd0,
      fun _ => by rw [hUnf, hpep1, hed1, hEsc1, hMul]; simp [hActB, hEscLt],
      fun h => by rw [hd0] at h; exact absurd h (by decide)⟩
  · intro _ hEscGe
    have hEsc9 : esc.toNat = 9 := by omega
    refine ⟨rfl, by rw [hpep1]; omega, by rw [hpep1, hed1]; omega, hEscLe, hEvLt,
      Or.inr rfl, Or.inl hd0,
      fun _ => by rw [hUnf, hpep1, hed1]; simp [hEsc9],
      fun h => by rw [hd0] at h; exact absurd h (by decide)⟩
  · intro hEsc0 hDg0
    have hDg0N : stepImpByteAt raw pe.toNat - 48 = 0 := by rw [← hDgEq, hDg0]; rfl
    refine ⟨rfl, by rw [hpep1]; omega, by rw [hpep1, hed1]; omega, hEscLe, hEvLt,
      hHgB, Or.inl hd0,
      fun _ => by rw [hUnf, hpep1, hed1]; simp [hEsc0, hDg0N],
      fun h => by rw [hd0] at h; exact absurd h (by decide)⟩

private theorem siExpRes_eq {raw : List UInt8} {p2 pe2 ed ev : Nat} {eneg0 hgB : Bool}
    (hLt : p2 < raw.length)
    (hIsE : (stepImpByteAt raw p2 == 69 || stepImpByteAt raw p2 == 101) = true)
    (hEneg : eneg0 = (p2 + 1 < raw.length && stepImpByteAt raw (p2 + 1) == 45))
    {pe1N : Nat}
    (hPe1 : pe1N =
      if p2 + 1 < raw.length && stepImpByteAt raw (p2 + 1) == 45 then p2 + 2
      else if p2 + 1 < raw.length && stepImpByteAt raw (p2 + 1) == 43 then p2 + 2
      else p2 + 1)
    (hScan : stepImpScanExpFuel raw (raw.length - pe1N) pe1N 0 0 0 false = (pe2, ed, ev, hgB)) :
    stepImpScanExpPure raw p2 =
      if ed == 0 then none
      else some (pe2, if eneg0 then -(ev : Int) else (ev : Int), eneg0, hgB) := by
  unfold stepImpScanExpPure
  simp only [hLt, hIsE, decide_true, Bool.true_and, ↓reduceIte]
  have hPair : (if p2 + 1 < raw.length && stepImpByteAt raw (p2 + 1) == 45 then (true, p2 + 2)
      else if p2 + 1 < raw.length && stepImpByteAt raw (p2 + 1) == 43 then (false, p2 + 2)
      else (false, p2 + 1)) = (eneg0, pe1N) := by
    rw [hEneg, hPe1]
    by_cases ha : (decide (p2 + 1 < raw.length) && (stepImpByteAt raw (p2 + 1) == 45)) = true
    · simp [ha]
    · by_cases hb : (decide (p2 + 1 < raw.length) && (stepImpByteAt raw (p2 + 1) == 43)) = true <;>
        simp [ha, hb]
  rw [hPair]; dsimp only; rw [hScan]

/-! ## 3. Function 7a (`brep_stepimp_scan_exp_wp`) -/

/-- 7a. `brep_stepimp_scan_exp_wp` -/
public theorem brep_stepimp_scan_exp_wp (Γ : Env) :
    ∀ xs m Q X, brepStepimpScanExpSpec xs m Q X →
      Func.wp Γ brep_stepimp_scan_exp.body xs m Q X := by
  dsimp [brep_stepimp_scan_exp]
  rintro ⟨bufPtr, lenBv, posBv, outPtr, ⟨⟩⟩ m Q X ⟨raw, R, hLen, hPosLe, hm, hRo, hPost⟩
  have hBufM : StepImpBufAt bufPtr raw m := by
    rw [sep_comm] at hm; obtain ⟨mR, hmR, hEq⟩ := sep_extract_eq2 hm
    have hb := hRo mR hmR; exact ⟨hb.1, fun i hi => loadVal_frame hEq (hb.2 i hi)⟩
  have hMax := hBufM.1; have hLt64 := si_maxLen_lt
  unfold Func.wp brep_stepimp_scan_exp_body
  apply wp_join_group (ts := [])
    (P := fun () ml => ml = m ∧
      (posBv.toNat ≥ raw.length ∨
        (stepImpByteAt raw posBv.toNat ≠ 69 ∧ stepImpByteAt raw posBv.toNat ≠ 101)))
  · intro _ _ ml0 ⟨hml0, hNoExp⟩; rw [hml0]; dsimp only [Blocks.get]
    apply wp_store_slot64 (val := 0#64) hm; intro m1 hm1
    sym => fsteps_nogrp; ftactic =>
    have hRes : stepImpScanExpPure raw posBv.toNat = some (posBv.toNat, 0, false, false) := by
      unfold stepImpScanExpPure
      rcases hNoExp with hGe | ⟨h69, h101⟩
      · simp [show ¬ (posBv.toNat < raw.length) by omega]
      · simp [beq_eq_false_iff_ne.mpr h69, beq_eq_false_iff_ne.mpr h101]
    rw [hRes] at hPost
    have hEq : posBv <<< (2 : BitVec 64) =
        (BitVec.ofNat 64 posBv.toNat <<< (2 : Nat)) ||| 0#64 ||| 0#64 := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.or_zero, BitVec.or_zero]; rfl
    simpa [hEq] using hPost m1 hm1
  · intro Jno hJno
    sym =>
      fsteps_nogrp
      · ftactic => exact ⟨rfl, Or.inl (by c0_grind)⟩
      · ftactic =>
        have hLt : posBv.toNat < raw.length := by c0_grind
        apply wp_join_group (ts := [])
          (P := fun () ml => ml = m ∧
            (stepImpByteAt raw posBv.toNat == 69 || stepImpByteAt raw posBv.toNat == 101) = true)
        · intro _ _ ml1 ⟨hml1, hIsE⟩; rw [hml1]; dsimp only [Blocks.get]
          have hp1 := si_bv64_add1 (x := posBv) (by omega)
          let eneg0 : Bool := posBv.toNat + 1 < raw.length &&
            stepImpByteAt raw (posBv.toNat + 1) == 45
          let pe1N : Nat :=
            if posBv.toNat + 1 < raw.length &&
              stepImpByteAt raw (posBv.toNat + 1) == 45 then posBv.toNat + 2
            else if posBv.toNat + 1 < raw.length &&
              stepImpByteAt raw (posBv.toNat + 1) == 43 then posBv.toNat + 2
            else posBv.toNat + 1
          have hPe1Le : pe1N ≤ raw.length := by
            dsimp only [pe1N]
            by_cases ha : (decide (posBv.toNat + 1 < raw.length) &&
                (stepImpByteAt raw (posBv.toNat + 1) == 45)) = true
            · simp only [ha, ↓reduceIte]
              have := (Bool.and_eq_true _ _ ▸ ha).1 |> decide_eq_true_eq.mp; omega
            · simp only [ha, Bool.false_eq_true, ↓reduceIte]
              by_cases hb : (decide (posBv.toNat + 1 < raw.length) &&
                  (stepImpByteAt raw (posBv.toNat + 1) == 43)) = true
              · simp only [hb, ↓reduceIte]
                have := (Bool.and_eq_true _ _ ▸ hb).1 |> decide_eq_true_eq.mp; omega
              · simp only [hb, Bool.false_eq_true, ↓reduceIte]; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              apply wp_join_group (ts := [i64, i64])
                (P := fun (pe1Bv, enegBv, ()) mlE =>
                  mlE = m ∧ pe1Bv.toNat = pe1N ∧ enegBv = (if eneg0 then 1#64 else 0#64))
              · rintro _ ⟨pe1Bv, enegBv, ⟨⟩⟩ mlE ⟨hmlE, hPe1, hEnegBv⟩; rw [hmlE]
                let eRes := stepImpScanExpFuel raw (raw.length - pe1N) pe1N 0 0 0 false
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    floop_inv
                      (inv := fun (pe, ed, esc, ev, hg, d3, ()) ml =>
                        ml = m ∧ SiExpInv raw eRes m pe ed esc ev hg d3 ml)
                      (μ := fun (pe, _, _, _, _, d3, ()) =>
                        (raw.length - pe.toNat) * 2 + (if d3 = 0 then 1 else 0))
                    · fjump
                      refine ⟨rfl, rfl, by rw [hPe1]; exact hPe1Le, by simp, by simp, by simp,
                        Or.inl rfl, Or.inl rfl, fun _ => by dsimp only [eRes]; rw [hPe1]; rfl,
                        fun h => absurd h (by decide)⟩
                    · rename_i hM3 hInvE
                      sym => fsteps_nogrp; ftactic =>
                      apply wp_join_group (ts := [])
                        (P := fun () ml3e => ml3e = m ∧ (pe.toNat ≥ raw.length ∨ d3 ≠ 0))
                      · intro _ _ ml3e ⟨hml3e, hExit3⟩; rw [hml3e]; dsimp only [Blocks.get]
                        rcases hInvE with ⟨_, hPeLe, _, hEscLe, hEvLt, hHgB, hD3, hE3_0, hE3_1⟩
                        have hEResFin : eRes = (pe.toNat, ed.toNat, ev.toNat, hg == 1) := by
                          by_cases hd3_0 : d3 = 0
                          · rw [hE3_0 hd3_0]; apply scanExp_stop; intro hLtE
                            rcases hExit3 with hGe | hNe
                            · omega
                            · exact absurd hd3_0 hNe
                          · exact hE3_1 (hD3.resolve_left hd3_0)
                        have hResEq := siExpRes_eq hLt hIsE rfl rfl hEResFin
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            have hEd0 : ed.toNat = 0 := by c0_grind
                            rw [hResEq] at hPost
                            simp only [hEd0, beq_self_eq_true, ↓reduceIte] at hPost
                            exact hPost m hm
                          · ftactic =>
                            have hEdNe : ed.toNat ≠ 0 := by c0_grind
                            have hPeEq : BitVec.ofNat 64 pe.toNat = pe := by
                              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
                            have hHgEq : (hg <<< (1 : BitVec 64)) =
                              if (hg == 1) then 2#64 else 0#64 := by
                              rcases hHgB with h | h <;> rw [h] <;> decide
                            sym =>
                              fsteps
                              · ftactic =>
                                have hEnT : eneg0 = true := by
                                  cases hE0 : eneg0
                                  · rw [hE0] at hEnegBv; exact absurd hEnegBv (by assumption)
                                  · rfl
                                have hNegE : 0 - ev = BitVec.ofInt 64 (-(ev.toNat : Int)) := by
                                  conv =>
                                    lhs
                                    rw [← BitVec.setWidth_eq (x := ev), ← BitVec.ofNat_toNat]
                                  exact si_bv64_neg_ofNat
                                apply wp_store_slot64 hm; intro m1 hm1
                                dsimp only [Arg.val] at hm1; rw [hNegE] at hm1
                                sym => fsteps; ftactic =>
                                dsimp only [eneg0] at hEnT
                                rw [hResEq] at hPost
                                simp only [beq_eq_false_iff_ne.mpr hEdNe, Bool.false_eq_true,
                                  ↓reduceIte,
                                  hEnT] at hPost
                                rcases hHgB with hHg0 | hHg1
                                · subst hHg0; simpa [hPeEq, hEnegBv, eneg0, hEnT] using hPost m1 hm1
                                · subst hHg1; simpa [hPeEq, hEnegBv, eneg0, hEnT] using hPost m1 hm1
                              · ftactic =>
                                have hEnF : eneg0 = false := by
                                  cases hE0 : eneg0
                                  · rfl
                                  · rw [hE0] at hEnegBv
                                    exact absurd (by assumption : enegBv =
                                      0) (by rw [hEnegBv]; decide)
                                have hPosE : ev = BitVec.ofInt 64 (ev.toNat : Int) := by
                                  rw [si_bv64_ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
                                apply wp_store_slot64 hm; intro m1 hm1
                                dsimp only [Arg.val] at hm1; rw [hPosE] at hm1
                                sym => fsteps; ftactic =>
                                dsimp only [eneg0] at hEnF
                                rw [hResEq] at hPost
                                simp only [beq_eq_false_iff_ne.mpr hEdNe, Bool.false_eq_true,
                                  ↓reduceIte,
                                  hEnF] at hPost
                                rcases hHgB with hHg0 | hHg1
                                · subst hHg0; simpa [hPeEq, hEnegBv, eneg0, hEnF] using hPost m1 hm1
                                · subst hHg1; simpa [hPeEq, hEnegBv, eneg0, hEnF] using hPost m1 hm1
                      · intro Je3 hJe3
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                            have hLtE : pe.toNat < raw.length := by c0_grind
                            have hd3_0 : d3 = 0 := by assumption
                            apply wp_load_buf_byte_ro hm hRo hLtE
                            sym =>
                              fsteps
                              all_goals (ftactic =>
                                first
                                | (rw [si_bv64_add1 (x := pe) (by omega)]; omega)
                                | (rw [hd3_0]; change ((raw.length - pe.toNat) * 2 + 0) <
                                    (raw.length - pe.toNat) * 2 + 1; omega)
                                | exact ⟨rfl, siExpInv_step_stop hInvE hd3_0 (by
                                    rw [← si_bv64_byte_load hLtE]; c0_grind)⟩
                                | (have hDig : 48 ≤ stepImpByteAt raw pe.toNat ∧
                                       stepImpByteAt raw pe.toNat ≤ 57 := by
                                     rw [← si_bv64_byte_load hLtE]; c0_grind
                                   have hDgEq : (BitVec.setWidth 64
                                       (raw[pe.toNat]'hLtE).toBitVec - 48).toNat =
                                       stepImpByteAt raw pe.toNat - 48 := by
                                     have hb := si_bv64_byte_load hLtE; c0_grind
                                   have hS := siExpInv_step_dig hMax hInvE hd3_0 hLtE hDig hDgEq
                                   first
                                   | exact ⟨rfl, hS.1 (Or.inl (by c0_grind)) (by c0_grind)⟩
                                   | exact ⟨rfl, hS.1 (Or.inr (by assumption)) (by c0_grind)⟩
                                   | exact ⟨rfl, hS.2.1 (Or.inl (by c0_grind)) (by c0_grind)⟩
                                   | exact ⟨rfl, hS.2.1 (Or.inr (by assumption)) (by c0_grind)⟩
                                   | exact ⟨rfl, hS.2.2 (by c0_grind) (by assumption)⟩))
                          all_goals (ftactic =>
                            exact ⟨rfl,
                              by first | exact Or.inl (by c0_grind) | exact Or.inr (by assumption)⟩)
              · intro JeS hJeS
                sym =>
                  fsteps
                  · ftactic =>
                    have hLtE0 : (posBv + 1).toNat < raw.length := by c0_grind
                    apply wp_load_buf_byte_ro hm hRo hLtE0
                    sym =>
                      fsteps
                      · ftactic =>
                        have h45 : stepImpByteAt raw (posBv.toNat + 1) = 45 := by
                          have h := byte_eq_of_sw hLtE0 (v := 45) (by decide) (by assumption)
                          rwa [hp1] at h
                        have hp2 := si_bv64_add1 (x := posBv + 1) (by rw [hp1]; omega)
                        exact ⟨rfl,
                          by rw [hp2, hp1]; simp [pe1N, show posBv.toNat + 1 < raw.length by omega,
                            h45],
                          by simp [eneg0, show posBv.toNat + 1 < raw.length by omega, h45]⟩
                      · ftactic =>
                        have hNe45 : stepImpByteAt raw (posBv.toNat + 1) ≠ 45 := by
                          have h := byte_ne_of_sw hLtE0 (v := 45) (by decide) (by assumption)
                          rwa [hp1] at h
                        apply wp_load_buf_byte_ro hm hRo hLtE0
                        sym =>
                          fsteps
                          · ftactic =>
                            have h43 : stepImpByteAt raw (posBv.toNat + 1) = 43 := by
                              have h := byte_eq_of_sw hLtE0 (v := 43) (by decide) (by assumption)
                              rwa [hp1] at h
                            have hp2 := si_bv64_add1 (x := posBv + 1) (by rw [hp1]; omega)
                            exact ⟨rfl,
                              by rw [hp2, hp1]; simp [pe1N, show posBv.toNat +
                                1 < raw.length by omega,
                                h43],
                              by simp [eneg0, beq_eq_false_iff_ne.mpr hNe45]⟩
                          · ftactic =>
                            have hNe43 : stepImpByteAt raw (posBv.toNat + 1) ≠ 43 := by
                              have h := byte_ne_of_sw hLtE0 (v := 43) (by decide) (by assumption)
                              rwa [hp1] at h
                            exact ⟨rfl, by rw [hp1]; simp [pe1N, beq_eq_false_iff_ne.mpr hNe45,
                                beq_eq_false_iff_ne.mpr hNe43],
                              by simp [eneg0, beq_eq_false_iff_ne.mpr hNe45]⟩
                  · ftactic =>
                    have hNotLtE0 : ¬ (posBv.toNat + 1 < raw.length) := by rw [← hp1]; c0_grind
                    exact ⟨rfl, by rw [hp1]; simp [pe1N, hNotLtE0], by simp [eneg0, hNotLtE0]⟩
        · intro JIsE hJIsE
          apply wp_load_buf_byte_ro hm hRo hLt
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hNe69 := byte_ne_of_sw hLt (v := 69) (by decide) (by assumption)
              apply wp_load_buf_byte_ro hm hRo hLt
              sym =>
                fsteps_nogrp
                · ftactic =>
                  have hNe101 := byte_ne_of_sw hLt (v := 101) (by decide) (by assumption)
                  exact ⟨rfl, Or.inr ⟨hNe69, hNe101⟩⟩
                · ftactic =>
                  have h101 := byte_eq_of_sw hLt (v := 101) (by decide) (by assumption)
                  exact ⟨rfl, by simp [h101]⟩
            · ftactic =>
              have h69 := byte_eq_of_sw hLt (v := 69) (by decide) (by assumption)
              exact ⟨rfl, by simp [h69]⟩

/-! ## 4. Function 7b (`brep_stepimp_scale_s6_wp`) -/

/-- 7b. `brep_stepimp_scale_s6_wp` -/
public theorem brep_stepimp_scale_s6_wp (Γ : Env) :
    ∀ xs m Q X, brepStepimpScaleS6Spec xs m Q X →
      Func.wp Γ brep_stepimp_scale_s6.body xs m Q X := by
  dsimp [brep_stepimp_scale_s6]
  rintro ⟨sigBv, slBv, rdgBv, shBv, ⟨⟩⟩ m Q X ⟨hSlLe, hSigLt, hRdgLe, hShL, hShH, hQ⟩
  unfold Func.wp brep_stepimp_scale_s6_body
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hSpos : shBv.toInt > 0 :=
        (BitVec.slt_iff_toInt_lt (x := 0) (y := shBv)).mp (by assumption)
      have h18 : slBv.toNat = 18 := by c0_grind
      have hNone : stepImpScaleS6Pure sigBv.toNat slBv.toNat rdgBv.toNat shBv.toInt = none := by
        unfold stepImpScaleS6Pure; simp [hSpos, h18]
      simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ
    · ftactic =>
      have hSpos : shBv.toInt > 0 :=
        (BitVec.slt_iff_toInt_lt (x := 0) (y := shBv)).mp (by assumption)
      have hS18 : shBv.toInt > 18 :=
        (BitVec.slt_iff_toInt_lt (x := 18) (y := shBv)).mp (by assumption)
      have hNone : stepImpScaleS6Pure sigBv.toNat slBv.toNat rdgBv.toNat shBv.toInt = none := by
        unfold stepImpScaleS6Pure; simp [hSpos, hS18]
      simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ
    · ftactic =>
      have hSpos : shBv.toInt > 0 :=
        (BitVec.slt_iff_toInt_lt (x := 0) (y := shBv)).mp (by assumption)
      have hSlNe18 : slBv.toNat ≠ 18 := by c0_grind
      have hSLe18 : shBv.toInt ≤ 18 := by
        have h1 : BitVec.slt 18 shBv = false := by assumption
        by_cases hgt : (18 : Int) < shBv.toInt
        · have ht := (BitVec.slt_iff_toInt_lt (x := 18) (y := shBv)).mpr hgt
          rw [h1] at ht; cases ht
        · omega
      have hShNat : shBv.toNat = shBv.toInt.toNat := by
        conv => lhs; rw [← BitVec.ofInt_toInt (x := shBv),
          show shBv.toInt = (shBv.toInt.toNat : Int) by omega,
          si_bv64_ofInt_natCast, si_bv64_ofNat_toNat (by omega)]
      have hMagEq : stepImpScaleS6Pure sigBv.toNat slBv.toNat rdgBv.toNat shBv.toInt =
          stepImpMulPow10Checked sigBv.toNat shBv.toInt.toNat := by
        unfold stepImpScaleS6Pure; simp [hSpos, hSlNe18, show ¬ (shBv.toInt > 18) by omega]
      floop_inv
        (inv := fun (s, k, ()) ml =>
          ml = m ∧ k.toNat ≤ shBv.toInt.toNat ∧ s.toNat ≤ stepImpMaxS6 ∧
          stepImpScaleS6Pure sigBv.toNat slBv.toNat rdgBv.toNat shBv.toInt =
            stepImpMulPow10Checked s.toNat (shBv.toInt.toNat - k.toNat))
        (μ := fun (_, k, ()) => shBv.toInt.toNat - k.toNat)
      · fjump
        refine ⟨rfl, by simp, ?_, by simp [hMagEq]⟩
        have h17 :=
          Nat.lt_of_lt_of_le hSigLt (Nat.pow_le_pow_right (by decide) (by omega : slBv.toNat ≤ 17))
        unfold stepImpMaxS6; omega
      · rename_i hM4 hKle hSle hMeq
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hKlt : k.toNat < shBv.toInt.toNat := by rw [← hShNat]; c0_grind
            have hSub : shBv.toInt.toNat - k.toNat = (shBv.toInt.toNat - (k.toNat + 1)) + 1 := by
              omega
            have hOv : s.toNat > stepImpMaxS6Div10 := by unfold stepImpMaxS6Div10; c0_grind
            have hNone : stepImpScaleS6Pure sigBv.toNat slBv.toNat rdgBv.toNat shBv.toInt =
              none := by
              rw [hMeq, hSub, mulPow10_overflow hOv]
            simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ
          · ftactic =>
            have hKlt : k.toNat < shBv.toInt.toNat := by rw [← hShNat]; c0_grind
            have hk1 := si_bv64_add1 (x := k) (by omega)
            rw [hk1]; omega
          · ftactic =>
            have hKlt : k.toNat < shBv.toInt.toNat := by rw [← hShNat]; c0_grind
            have hSub : shBv.toInt.toNat - k.toNat = (shBv.toInt.toNat - (k.toNat + 1)) + 1 := by
              omega
            have hOk : ¬ (s.toNat > stepImpMaxS6Div10) := by unfold stepImpMaxS6Div10; c0_grind
            have hk1 := si_bv64_add1 (x := k) (by omega)
            have hs10 := si_mul10_toNat (x := s) (by unfold stepImpMaxS6Div10 at hOk; omega)
            refine ⟨rfl, by rw [hk1]; omega,
              by rw [hs10]; unfold stepImpMaxS6 stepImpMaxS6Div10 at *; omega,
              by rw [hMeq, hSub, hk1, hs10, mulPow10_step hOk]⟩
          · ftactic =>
            have hKeq : k.toNat = shBv.toInt.toNat := by rw [← hShNat]; c0_grind
            have hSome : stepImpScaleS6Pure sigBv.toNat slBv.toNat rdgBv.toNat shBv.toInt =
              some s.toNat := by
              rw [hMeq, show shBv.toInt.toNat - k.toNat = 0 by omega]; rfl
            have hSeq : BitVec.ofNat 64 s.toNat = s := by
              rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
            simpa [hSome, stepImpOptOffBv, hSeq] using hQ
    · ftactic =>
      have hS0 : shBv.toInt = 0 := by have hE : shBv = 0 := (by assumption); rw [hE]; rfl
      have hR5 : rdgBv.toNat ≥ 5 := by c0_grind
      have hGe : sigBv.toNat ≥ stepImpMaxS6 := by unfold stepImpMaxS6; c0_grind
      have hNone : stepImpScaleS6Pure sigBv.toNat slBv.toNat rdgBv.toNat shBv.toInt = none := by
        unfold stepImpScaleS6Pure; simp [hS0, hR5, hGe]
      simpa [hNone, stepImpOptOffBv, stepImpErr] using hQ
    · ftactic =>
      have hS0 : shBv.toInt = 0 := by have hE : shBv = 0 := (by assumption); rw [hE]; rfl
      have hR5 : rdgBv.toNat ≥ 5 := by c0_grind
      have hLtM : sigBv.toNat < stepImpMaxS6 := by unfold stepImpMaxS6; c0_grind
      have hS1 := si_bv64_add1 (x := sigBv) (by unfold stepImpMaxS6 at hLtM; omega)
      have hSome : stepImpScaleS6Pure sigBv.toNat slBv.toNat rdgBv.toNat shBv.toInt =
          some (sigBv.toNat + 1) := by
        unfold stepImpScaleS6Pure; simp [hS0, hR5, show ¬ (sigBv.toNat ≥ stepImpMaxS6) by omega]
      have hEq : BitVec.ofNat 64 (sigBv.toNat + 1) = sigBv + 1 := by
        apply BitVec.eq_of_toNat_eq
        rw [si_bv64_ofNat_toNat (by unfold stepImpMaxS6 at hLtM; omega), hS1]
      simpa [hSome, stepImpOptOffBv, hEq] using hQ
    · ftactic =>
      have hS0 : shBv.toInt = 0 := by have hE : shBv = 0 := (by assumption); rw [hE]; rfl
      have hRlt : ¬ (rdgBv.toNat ≥ 5) := by c0_grind
      have hSome : stepImpScaleS6Pure sigBv.toNat slBv.toNat rdgBv.toNat shBv.toInt =
        some sigBv.toNat := by
        unfold stepImpScaleS6Pure; simp [hS0, hRlt]
      have hEq : BitVec.ofNat 64 sigBv.toNat = sigBv := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      simpa [hSome, stepImpOptOffBv, hEq] using hQ
    · ftactic =>
      have hSneg : shBv.toInt < 0 := by
        have h1 : BitVec.slt 0 shBv = false := by assumption
        have h2 : shBv ≠ 0 := by assumption
        have hLe0 : shBv.toInt ≤ 0 := by
          by_cases hgt : (0 : Int) < shBv.toInt
          · have ht := (BitVec.slt_iff_toInt_lt (x := 0) (y := shBv)).mpr hgt
            rw [h1] at ht; cases ht
          · omega
        have hNe0 : shBv.toInt ≠ 0 := by
          intro hz; apply h2; rw [← BitVec.ofInt_toInt (x := shBv), hz]; rfl
        omega
      have hKNat : (0 - shBv).toNat = (-shBv.toInt).toNat := by
        conv => lhs; rw [← BitVec.ofInt_toInt (x := shBv), si_bv64_sub_neg_ofInt,
          show -shBv.toInt = ((-shBv.toInt).toNat : Int) by omega,
          si_bv64_ofInt_natCast, si_bv64_ofNat_toNat (by omega)]
      have hK19 : (-shBv.toInt).toNat ≥ 19 := by rw [← hKNat]; c0_grind
      have hSome : stepImpScaleS6Pure sigBv.toNat slBv.toNat rdgBv.toNat shBv.toInt = some 0 := by
        unfold stepImpScaleS6Pure
        simp [show ¬ (shBv.toInt > 0) by omega,
          show (shBv.toInt == 0) = false from beq_eq_false_iff_ne.mpr (by omega), hK19]
      simpa [hSome, stepImpOptOffBv] using hQ
    · ftactic =>
      have hSneg : shBv.toInt < 0 := by
        have h1 : BitVec.slt 0 shBv = false := by assumption
        have h2 : shBv ≠ 0 := by assumption
        have hLe0 : shBv.toInt ≤ 0 := by
          by_cases hgt : (0 : Int) < shBv.toInt
          · have ht := (BitVec.slt_iff_toInt_lt (x := 0) (y := shBv)).mpr hgt
            rw [h1] at ht; cases ht
          · omega
        have hNe0 : shBv.toInt ≠ 0 := by
          intro hz; apply h2; rw [← BitVec.ofInt_toInt (x := shBv), hz]; rfl
        omega
      have hKNat : (0 - shBv).toNat = (-shBv.toInt).toNat := by
        conv => lhs; rw [← BitVec.ofInt_toInt (x := shBv), si_bv64_sub_neg_ofInt,
          show -shBv.toInt = ((-shBv.toInt).toNat : Int) by omega,
          si_bv64_ofInt_natCast, si_bv64_ofNat_toNat (by omega)]
      have hKlt19 : (-shBv.toInt).toNat < 19 := by rw [← hKNat]; c0_grind
      floop_inv
        (inv := fun (s, j, ()) ml =>
          ml = m ∧ 1 ≤ j.toNat ∧ j.toNat ≤ (-shBv.toInt).toNat ∧ s.toNat < 10 ^ 18 ∧
          stepImpDivPow10 sigBv.toNat ((-shBv.toInt).toNat - 1) =
            stepImpDivPow10 s.toNat ((-shBv.toInt).toNat - j.toNat))
        (μ := fun (_, j, ()) => (-shBv.toInt).toNat - j.toNat)
      · fjump
        refine ⟨rfl, by decide, by change 1 ≤ _; omega,
          Nat.lt_of_lt_of_le hSigLt (Nat.pow_le_pow_right (by decide) hSlLe), rfl⟩
      · rename_i hM5 hJge hJle hSlt hDeq
        sym =>
          fsteps_nogrp
          · ftactic =>
            have hJlt : j.toNat < (-shBv.toInt).toNat := by rw [← hKNat]; c0_grind
            have hj1 := si_bv64_add1 (x := j) (by omega)
            rw [hj1]; omega
          · ftactic =>
            have hJlt : j.toNat < (-shBv.toInt).toNat := by rw [← hKNat]; c0_grind
            have hSub : (-shBv.toInt).toNat - j.toNat = ((-shBv.toInt).toNat - (j.toNat + 1)) +
              1 := by omega
            have hj1 := si_bv64_add1 (x := j) (by omega)
            have hD10 := si_div10_toNat s
            refine ⟨rfl, by rw [hj1]; omega, by rw [hj1]; omega,
              by rw [hD10]; omega, by rw [hDeq, hSub, hj1, hD10]; rfl⟩
          · ftactic =>
            have hJeq : j.toNat = (-shBv.toInt).toNat := by rw [← hKNat]; c0_grind
            have hSfin : stepImpDivPow10 sigBv.toNat ((-shBv.toInt).toNat - 1) = s.toNat := by
              rw [hDeq, show (-shBv.toInt).toNat - j.toNat = 0 by omega]; rfl
            have hQnat := si_div10_toNat s
            have hRnat := si_rem10_toNat s
            have hR5 : s.toNat % 10 ≥ 5 := by rw [← hRnat]; c0_grind
            have hQ1 := si_bv64_add1 (x := s / 10) (by rw [hQnat]; omega)
            have hSome : stepImpScaleS6Pure sigBv.toNat slBv.toNat rdgBv.toNat shBv.toInt =
                some (s.toNat / 10 + 1) := by
              unfold stepImpScaleS6Pure
              simp [show ¬ (shBv.toInt > 0) by omega,
                show (shBv.toInt == 0) = false from beq_eq_false_iff_ne.mpr (by omega),
                show ¬ ((-shBv.toInt).toNat ≥ 19) by omega, hSfin, hR5]
            have hEq : BitVec.ofNat 64 (s.toNat / 10 + 1) = s / 10 + 1 := by
              apply BitVec.eq_of_toNat_eq
              rw [si_bv64_ofNat_toNat (by have := hSlt; omega), hQ1, hQnat]
            simpa [hSome, stepImpOptOffBv, hEq] using hQ
          · ftactic =>
            have hJeq : j.toNat = (-shBv.toInt).toNat := by rw [← hKNat]; c0_grind
            have hSfin : stepImpDivPow10 sigBv.toNat ((-shBv.toInt).toNat - 1) = s.toNat := by
              rw [hDeq, show (-shBv.toInt).toNat - j.toNat = 0 by omega]; rfl
            have hQnat := si_div10_toNat s
            have hRnat := si_rem10_toNat s
            have hRlt : ¬ (s.toNat % 10 ≥ 5) := by rw [← hRnat]; c0_grind
            have hSome : stepImpScaleS6Pure sigBv.toNat slBv.toNat rdgBv.toNat shBv.toInt =
                some (s.toNat / 10) := by
              unfold stepImpScaleS6Pure
              simp [show ¬ (shBv.toInt > 0) by omega,
                show (shBv.toInt == 0) = false from beq_eq_false_iff_ne.mpr (by omega),
                show ¬ ((-shBv.toInt).toNat ≥ 19) by omega, hSfin, hRlt]
            have hEq : BitVec.ofNat 64 (s.toNat / 10) = s / 10 := by
              apply BitVec.eq_of_toNat_eq; rw [si_bv64_ofNat_toNat (by have := hSlt; omega), hQnat]
            simpa [hSome, stepImpOptOffBv, hEq] using hQ

/-! ## 5. Function 7 (`brep_stepimp_parse_fixed_s6_into_wp`) -/

/-- 7. `brep_stepimp_parse_fixed_s6_into_wp` -/
public theorem brep_stepimp_parse_fixed_s6_into_wp (Γ : Env)
    (hScanExp : Γ.Has "brep_stepimp_scan_exp" brepStepimpScanExpSpec)
    (hScale : Γ.Has "brep_stepimp_scale_s6" brepStepimpScaleS6Spec) :
    ∀ xs m Q X, brepStepimpParseFixedS6IntoSpec xs m Q X →
      Func.wp Γ brep_stepimp_parse_fixed_s6_into.body xs m Q X := by
  dsimp [brep_stepimp_parse_fixed_s6_into]
  rintro ⟨bufPtr, lenBv, posBv, outPtr, ⟨⟩⟩ m Q X ⟨raw, R, hLen, hm, hRo, hPost⟩
  have hBufM : StepImpBufAt bufPtr raw m := by
    rw [sep_comm] at hm; obtain ⟨mR, hmR, hEq⟩ := sep_extract_eq2 hm
    have hb := hRo mR hmR; exact ⟨hb.1, fun i hi => loadVal_frame hEq (hb.2 i hi)⟩
  have hMax := hBufM.1; have hLt64 := si_maxLen_lt
  unfold Func.wp brep_stepimp_parse_fixed_s6_into_body
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hNone : stepImpParseFixedS6Core raw posBv.toNat = none := by
        unfold stepImpParseFixedS6Core; simp [show posBv.toNat ≥ raw.length by omega]
      rw [hNone] at hPost; exact hPost m hm
    · ftactic =>
      have hPosLt : posBv.toNat < raw.length := by omega
      apply wp_load_buf_byte_ro hm hRo hPosLt
      let neg0 : Bool := (stepImpByteAt raw posBv.toNat == 45)
      let pos1N : Nat :=
        if stepImpByteAt raw posBv.toNat == 45 then posBv.toNat + 1
        else if stepImpByteAt raw posBv.toNat == 43 then posBv.toNat + 1
        else posBv.toNat
      have hCore1 := parseFixedS6Core_eq_afterSign hPosLt
      have hPos1Le : pos1N ≤ raw.length := by
        dsimp only [pos1N]
        by_cases h45 : (stepImpByteAt raw posBv.toNat == 45) = true
        · simp only [h45, ↓reduceIte]; omega
        · by_cases h43 : (stepImpByteAt raw posBv.toNat == 43) = true
          · simp only [h45, h43, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [h45, h43, Bool.false_eq_true, ↓reduceIte]; omega
      let st1Ref := stepImpScanIntFuel raw (raw.length - pos1N)
        { pos := pos1N, intDigits := 0, sig := 0, sigLen := 0,
          roundDg := 0, extra := 0, lsdExp := 0 }
      apply wp_join_group (ts := [i64, i64])
        (P := fun (pos1Bv, negBv, ()) ml =>
          ml = m ∧ pos1Bv.toNat = pos1N ∧ negBv = (if neg0 then 1#64 else 0#64))
      · rintro _ ⟨pos1Bv, negBv, ⟨⟩⟩ ml ⟨hml, hP1, hNegBv⟩; rw [hml]; dsimp only [Blocks.get]
        sym =>
          fsteps_nogrp
          ftactic =>
            floop_inv
              (inv := fun (p, intD, sig, sigL, rdg, ext, lsdE, d1, ()) ml =>
                ml = m ∧ SiIntInv raw st1Ref m p intD sig sigL rdg ext lsdE d1 ml)
              (μ := fun (p, _, _, _, _, _, _, d1, ()) =>
                (raw.length - p.toNat) * 2 + (if d1 = 0 then 1 else 0))
            · fjump
              refine ⟨rfl, rfl, by rw [hP1]; exact hPos1Le, by simp, by simp, by simp, by simp,
                by simp, by simp, by simp, Or.inl rfl,
                fun _ => by dsimp only [st1Ref]; rw [hP1]; rfl, fun h => absurd h (by decide)⟩
            · rename_i hM hInv
              sym => fsteps_nogrp; ftactic =>
              apply wp_join_group (ts := [])
                (P := fun () mle => mle = m ∧ (p.toNat ≥ raw.length ∨ d1 ≠ 0))
              · intro _ _ mle ⟨hmle, hExit1⟩; rw [hmle]; dsimp only [Blocks.get]
                rcases hInv with ⟨_, hLe, _, hSlLe, hSigLt, hRdgLe, hExtLe, hLsdGe, hLsdLe,
                  hD1, hE0, hE1⟩
                have hSt1Fin : st1Ref =
                    { pos := p.toNat, intDigits := intD.toNat, sig := sig.toNat,
                      sigLen := sigL.toNat, roundDg := rdg.toNat, extra := ext.toNat,
                      lsdExp := lsdE.toInt } := by
                  by_cases hd0 : d1 = 0
                  · rw [hE0 hd0]
                    let st : StepImpRealScan :=
                      { pos := p.toNat, intDigits := intD.toNat, sig := sig.toNat,
                        sigLen := sigL.toNat, roundDg := rdg.toNat, extra := ext.toNat,
                        lsdExp := lsdE.toInt }
                    exact scanInt_stop (st := st) (fun hLt => by
                      dsimp only [st] at hLt
                      rcases hExit1 with hGe | hNe
                      · omega
                      · exact absurd hd0 hNe)
                  · exact hE1 (hD1.resolve_left hd0)
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hId0 : st1Ref.intDigits = 0 := by rw [hSt1Fin]; dsimp only; c0_grind
                    have hNone : stepImpParseFixedS6Core raw posBv.toNat = none := by
                      rw [hCore1]; unfold siRefAfterSign
                      change (if st1Ref.intDigits == 0 then none else _) = none
                      simp [hId0]
                    rw [hNone] at hPost; exact hPost m hm
                  · ftactic =>
                    have hIdPos : st1Ref.intDigits ≠ 0 := by rw [hSt1Fin]; dsimp only; c0_grind
                    let st2Ref := siRefFrac raw st1Ref
                    apply wp_join_group (ts := [i64, i64, i64, i64, i64, i64])
                      (P := fun (p2, sig2, sigL2, rdg2, ext2, lsdE2, ()) ml2 =>
                        ml2 = m ∧ p2.toNat ≤ raw.length ∧ sigL2.toNat ≤ 18 ∧
                        sig2.toNat < 10 ^ sigL2.toNat ∧ rdg2.toNat ≤ 9 ∧
                        -(raw.length : Int) ≤ lsdE2.toInt ∧ lsdE2.toInt ≤ (raw.length : Int) ∧
                        st2Ref = { pos := p2.toNat, intDigits := st1Ref.intDigits,
                                   sig := sig2.toNat, sigLen := sigL2.toNat,
                                   roundDg := rdg2.toNat, extra := ext2.toNat,
                                   lsdExp := lsdE2.toInt })
                    · rintro _ ⟨p2, sig2, sigL2, rdg2, ext2, lsdE2, ⟨⟩⟩ ml2
                        ⟨hml2, hP2Le, hSl2Le, hSig2Lt, hRdg2Le, hLsd2Ge, hLsd2Le, hSt2⟩
                      rw [hml2]
                      apply wp_call_stepimp_scan_exp hScanExp hLen hP2Le hm hRo
                      · intro hExpNone m1 hm1
                        dsimp only [Arg.val] at hExpNone ⊢; rw [stepImpErr]
                        sym => fsteps_nogrp; ftactic =>
                        have hNone : stepImpParseFixedS6Core raw posBv.toNat = none := by
                          rw [hCore1]; unfold siRefAfterSign
                          have hS1' : stepImpScanIntFuel raw (raw.length - pos1N)
                              { pos := pos1N, intDigits := 0, sig := 0, sigLen := 0,
                                roundDg := 0, extra := 0, lsdExp := 0 } = st1Ref := rfl
                          change (let st1 := st1Ref; if st1.intDigits == 0 then none
                            else let st2 := st2Ref; match stepImpScanExpPure raw st2.pos with
                              | none => none
                              | some (posEnd, eVal, eneg, huge) =>
                                if st2.sigLen == 0 then some (0, posEnd)
                                else if huge then if eneg then some (0, posEnd) else none
                                else match stepImpScaleS6Pure st2.sig st2.sigLen st2.roundDg
                                    (st2.lsdExp + eVal + 6) with
                                  | none => none
                                  | some mag =>
                                    some (if neg0 && mag != 0 then -(mag : Int) else (mag : Int),
                                      posEnd)) = none
                          dsimp only; rw [hSt2]; dsimp only
                          simp [show (st1Ref.intDigits == 0) = false from
                            beq_eq_false_iff_ne.mpr hIdPos, hExpNone]
                        rw [hNone] at hPost; exact hPost m1 hm1
                      · intro posEnd eVal eneg huge hExpSome m1 hm1
                        dsimp only [Arg.val] at hExpSome ⊢
                        have hExpB := scanExpPure_bounds hP2Le hExpSome
                        have hExpPos := hExpB.1; have hExpLo := hExpB.2.1; have hExpHi := hExpB.2.2
                        have hEp := si_epack_props (posEnd := posEnd) (eneg := eneg) (huge := huge)
                          (by omega)
                        dsimp only at hEp
                        have hEpNe := hEp.1; have hEpSh := hEp.2.1
                        have hEpHg := hEp.2.2.1; have hEpEn := hEp.2.2.2
                        clear hEp hExpB
                        have hCoreExp : stepImpParseFixedS6Core raw posBv.toNat =
                            if sigL2.toNat == 0 then some (0, posEnd)
                            else if huge then if eneg then some (0, posEnd) else none
                            else match stepImpScaleS6Pure sig2.toNat sigL2.toNat rdg2.toNat
                                (lsdE2.toInt + eVal + 6) with
                              | none => none
                              | some mag =>
                                some (if neg0 && mag != 0 then -(mag : Int) else (mag : Int),
                                      posEnd) := by
                          rw [hCore1]; unfold siRefAfterSign
                          change (let st1 := st1Ref; if st1.intDigits == 0 then none
                            else let st2 := st2Ref; match stepImpScanExpPure raw st2.pos with
                              | none => none
                              | some (posEnd, eVal, eneg, huge) =>
                                if st2.sigLen == 0 then some (0, posEnd)
                                else if huge then if eneg then some (0, posEnd) else none
                                else match stepImpScaleS6Pure st2.sig st2.sigLen st2.roundDg
                                    (st2.lsdExp + eVal + 6) with
                                  | none => none
                                  | some mag =>
                                    some (if neg0 && mag != 0 then -(mag : Int) else (mag : Int),
                                      posEnd)) = _
                          dsimp only; rw [hSt2]; dsimp only
                          simp [show (st1Ref.intDigits == 0) = false from
                            beq_eq_false_iff_ne.mpr hIdPos, hExpSome]
                        have hm1Slot : (stepImpSlot64 outPtr ⋆ R) m1 :=
                          sep_mono (fun _ hc => ⟨BitVec.ofInt 64 eVal, hc⟩) hm1
                        have hEvToInt : (BitVec.ofInt 64 eVal).toInt = eVal :=
                          si_bv64_ofInt_toInt (by omega) (by omega)
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              exfalso; exact hEpNe (by simpa [stepImpErr] using (by assumption))
                          · ftactic =>
                            have hSl0 : sigL2.toNat = 0 := by c0_grind
                            rw [hCoreExp] at hPost
                            simp only [hSl0, beq_self_eq_true, ↓reduceIte] at hPost
                            simpa [hEpSh] using hPost _ (by assumption)
                          · ftactic =>
                            have hSlNe : sigL2.toNat ≠ 0 := by
                              intro h; exact (by assumption : sigL2 ≠ 0) (BitVec.eq_of_toNat_eq h)
                            have hHgT : huge = true := by
                              cases hH : huge
                              · subst hH; simp only [Bool.false_eq_true, ↓reduceIte] at hEpHg
                                exact absurd hEpHg (by assumption)
                              · rfl
                            have hEnT : eneg = true := by
                              cases hE : eneg
                              · subst hE; simp only [Bool.false_eq_true, ↓reduceIte] at hEpEn
                                exact absurd hEpEn (by assumption)
                              · rfl
                            rw [hCoreExp] at hPost
                            simp only [beq_eq_false_iff_ne.mpr hSlNe, Bool.false_eq_true,
                              ↓reduceIte, hHgT, hEnT] at hPost
                            simpa [hEpSh] using hPost _ (by assumption)
                          · ftactic =>
                            have hSlNe : sigL2.toNat ≠ 0 := by
                              intro h; exact (by assumption : sigL2 ≠ 0) (BitVec.eq_of_toNat_eq h)
                            have hHgT : huge = true := by
                              cases hH : huge
                              · subst hH; simp only [Bool.false_eq_true, ↓reduceIte] at hEpHg
                                exact absurd hEpHg (by assumption)
                              · rfl
                            have hEnF : eneg = false := by
                              cases hE : eneg
                              · rfl
                              · subst hE; simp only [↓reduceIte] at *
                                rw [hEpEn] at *; exact absurd (by assumption : 1#64 = 0) (by decide)
                            rw [hCoreExp] at hPost
                            simp only [beq_eq_false_iff_ne.mpr hSlNe, Bool.false_eq_true,
                              ↓reduceIte, hHgT, hEnF] at hPost
                            exact hPost m1 hm1Slot
                          · ftactic =>
                            have hSlNe : sigL2.toNat ≠ 0 := by
                              intro h; exact (by assumption : sigL2 ≠ 0) (BitVec.eq_of_toNat_eq h)
                            have hHgF : huge = false := by
                              cases hH : huge
                              · rfl
                              · subst hH; simp only [↓reduceIte] at *
                                rw [hEpHg] at *; exact absurd (by assumption : 1#64 = 0) (by decide)
                            have hShEq := si_shift_toInt hMax hLsd2Ge hLsd2Le
                              (by rw [hEvToInt]; exact hExpLo) (by rw [hEvToInt]; exact hExpHi)
                            rw [hEvToInt] at hShEq
                            have hRL : (raw.length : Int) ≤ 67108864 := by
                              unfold stepImpMaxLen at hMax; exact Int.ofNat_le.mpr hMax
                            have hLsdBnd : -(67108864 : Int) ≤ lsdE2.toInt ∧
                              lsdE2.toInt ≤ 67108864 :=
                              ⟨Int.le_trans (Int.neg_le_neg hRL) hLsd2Ge, Int.le_trans hLsd2Le hRL⟩
                            apply wp_call_stepimp_scale_s6 hScale hSl2Le hSig2Lt hRdg2Le
                              (by rw [hShEq]; omega) (by rw [hShEq]; omega)
                            dsimp only [Arg.val]; rw [hShEq]
                            cases hSc : stepImpScaleS6Pure sig2.toNat sigL2.toNat rdg2.toNat
                                (lsdE2.toInt + eVal + 6) with
                            | none =>
                              simp only [stepImpOptOffBv, stepImpErr]
                              sym => fsteps_nogrp; ftactic =>
                              rw [hCoreExp] at hPost
                              simp only [beq_eq_false_iff_ne.mpr hSlNe, hHgF, Bool.false_eq_true,
                                ↓reduceIte, hSc] at hPost
                              exact hPost m1 hm1Slot
                            | some mag =>
                              simp only [stepImpOptOffBv]
                              have hMagLe := scaleS6Pure_le hSl2Le hSig2Lt hSc
                              have hMagNe : BitVec.ofNat 64 mag ≠ stepImpErr := by
                                intro hE; have h1 := congrArg BitVec.toNat hE
                                rw [si_bv64_ofNat_toNat (by unfold stepImpMaxS6 at hMagLe; omega)]
                                  at h1
                                have h2 : stepImpErr.toNat = 0xFFFFFFFFFFFFFFFF := rfl
                                unfold stepImpMaxS6 at hMagLe; omega
                              have hMagNat := si_bv64_ofNat_toNat (n := mag)
                                (by unfold stepImpMaxS6 at hMagLe; omega)
                              sym =>
                                fsteps
                                · ftactic =>
                                    exfalso
                                    exact hMagNe (by simpa [stepImpErr] using (by assumption))
                                · ftactic =>
                                  rename_i hm2
                                  have hNegT : neg0 = true := by
                                    cases hN : neg0
                                    · rw [hN] at hNegBv; exact absurd hNegBv (by assumption)
                                    · rfl
                                  have hMagNz : mag ≠ 0 := by rw [← hMagNat]; c0_grind
                                  rw [hCoreExp] at hPost
                                  simp only [beq_eq_false_iff_ne.mpr hSlNe, hHgF,
                                    Bool.false_eq_true,
                                    ↓reduceIte, hSc, hNegT, show (mag != 0) = true from
                                      bne_iff_ne.mpr hMagNz, Bool.true_and] at hPost
                                  rw [si_bv64_neg_ofNat] at hm2
                                  simpa [hEpSh] using hPost _ hm2
                                all_goals (ftactic =>
                                  rename_i hm2
                                  have hNotB : (neg0 && mag != 0) = false := by
                                    cases hN : neg0
                                    · rfl
                                    · rw [hN] at hNegBv; simp at hNegBv
                                      have hM0 : BitVec.ofNat 64 mag = 0 := by
                                        first
                                        | assumption
                                        | (exfalso; exact absurd ((by assumption : negBv =
                                            0).symm.trans hNegBv) (by decide))
                                      have : mag = 0 := by rw [← hMagNat, hM0]; rfl
                                      simp [this]
                                  rw [hCoreExp] at hPost
                                  simp only [beq_eq_false_iff_ne.mpr hSlNe, hHgF,
                                    Bool.false_eq_true,
                                    ↓reduceIte, hSc, hNotB] at hPost
                                  rw [← si_bv64_ofInt_natCast] at hm2
                                  simpa [hEpSh] using hPost _ hm2)
                    · intro Jf hJf
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                          have hLt1 : p.toNat < raw.length := by c0_grind
                          apply wp_load_buf_byte_ro hm hRo hLt1
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                              have h46 := byte_eq_of_sw hLt1 (v := 46) (by decide) (by assumption)
                              have hpp1 := si_bv64_add1 (x := p) (by omega)
                              have hSt2Init : st2Ref = stepImpScanFracFuel raw
                                  (raw.length - (p.toNat + 1)) 0
                                  { pos := p.toNat + 1, intDigits := st1Ref.intDigits,
                                    sig := sig.toNat, sigLen := sigL.toNat,
                                    roundDg := rdg.toNat, extra := ext.toNat,
                                    lsdExp := lsdE.toInt } := by
                                dsimp only [st2Ref]; unfold siRefFrac; rw [hSt1Fin]
                                simp [hLt1, h46]
                              floop_inv
                                (inv := fun (pf, sf, slf, rdgf, extf, lsdf, fp, d2, ()) ml =>
                                  ml = m ∧ SiFracInv raw st1Ref.intDigits st2Ref m
                                    pf sf slf rdgf extf lsdf fp d2 ml)
                                (μ := fun (pf, _, _, _, _, _, _, d2, ()) =>
                                  (raw.length - pf.toNat) * 2 + (if d2 = 0 then 1 else 0))
                              · fjump
                                refine ⟨rfl, rfl, by rw [hpp1]; omega, by decide,
                                  by rw [hpp1]; change (0 : Int) ≤ _; omega,
                                  hSlLe, hSigLt, hRdgLe, by rw [hpp1]; omega,
                                  by
                                    rw [hpp1]
                                    exact Int.le_trans
                                      (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) hLsdGe,
                                  Int.le_trans hLsdLe (Int.ofNat_le.mpr hLe), Or.inl rfl,
                                  fun _ => by rw [hpp1, hSt2Init]; rfl,
                                  fun h => absurd h (by decide)⟩
                              · rename_i hM2 hInvF
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                    have hLtf : pf.toNat < raw.length := by c0_grind
                                    have hd2_0 : d2 = 0 := by assumption
                                    apply wp_load_buf_byte_ro hm hRo hLtf
                                    sym =>
                                      fsteps
                                      all_goals (ftactic =>
                                        first
                                        | (rw [si_bv64_add1 (x := pf) (by omega)]; omega)
                                        | (rw [hd2_0]; change ((raw.length - pf.toNat) * 2 + 0) <
                                            (raw.length - pf.toNat) * 2 + 1; omega)
                                        | exact ⟨rfl, siFracInv_step_stop hInvF hd2_0 (by
                                            rw [← si_bv64_byte_load hLtf]; c0_grind)⟩
                                        | (have hDig : 48 ≤ stepImpByteAt raw pf.toNat ∧
                                               stepImpByteAt raw pf.toNat ≤ 57 := by
                                             rw [← si_bv64_byte_load hLtf]; c0_grind
                                           have hDgEq : (BitVec.setWidth 64
                                               (raw[pf.toNat]'hLtf).toBitVec - 48).toNat =
                                               stepImpByteAt raw pf.toNat - 48 := by
                                             have hb := si_bv64_byte_load hLtf; c0_grind
                                           have hS := siFracInv_step_dig hMax hInvF hd2_0 hLtf hDig
                                             hDgEq
                                           first
                                           | exact ⟨rfl, hS.1 (by assumption) (by assumption)⟩
                                           | exact ⟨rfl, hS.2.1 (by assumption) (by assumption)⟩
                                           | exact ⟨rfl, hS.2.2.1 (by assumption) (by c0_grind)⟩
                                           | exact ⟨rfl,
                                               hS.2.2.2.1 (by assumption) (by c0_grind)
                                                 (by assumption)⟩
                                           | exact ⟨rfl,
                                               hS.2.2.2.2 (by assumption) (by c0_grind)
                                                 (by assumption)⟩))
                                  all_goals (ftactic =>
                                    rcases hInvF with ⟨_, hPfLe, _, _, hSlfLe, hSfLt, hRdgfLe, _,
                                      hLsdfGe, hLsdfLe, hD2, hE2_0, hE2_1⟩
                                    have hSt2Fin : st2Ref =
                                        { pos := pf.toNat, intDigits := st1Ref.intDigits,
                                          sig := sf.toNat, sigLen := slf.toNat,
                                          roundDg := rdgf.toNat, extra := extf.toNat,
                                          lsdExp := lsdf.toInt } := by
                                      by_cases hd2_0 : d2 = 0
                                      · rw [hE2_0 hd2_0]
                                        let st : StepImpRealScan :=
                                          { pos := pf.toNat, intDigits := st1Ref.intDigits,
                                            sig := sf.toNat, sigLen := slf.toNat,
                                            roundDg := rdgf.toNat, extra := extf.toNat,
                                            lsdExp := lsdf.toInt }
                                        exact scanFrac_stop (st := st) (fun hLt => by
                                          dsimp only [st] at hLt; c0_grind)
                                      · exact hE2_1 (hD2.resolve_left hd2_0)
                                    exact ⟨rfl, hPfLe, hSlfLe, hSfLt, hRdgfLe,
                                      Int.le_trans (Int.neg_le_neg (Int.ofNat_le.mpr hPfLe))
                                        hLsdfGe,
                                      hLsdfLe, hSt2Fin⟩)
                            · ftactic =>
                              have hNe46 := byte_ne_of_sw hLt1 (v := 46) (by decide) (by assumption)
                              refine ⟨rfl, hLe, hSlLe, hSigLt, hRdgLe,
                                Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _))
                                  hLsdGe,
                                Int.le_trans hLsdLe (Int.ofNat_le.mpr hLe), ?_⟩
                              dsimp only [st2Ref]; unfold siRefFrac; rw [hSt1Fin]
                              simp [beq_eq_false_iff_ne.mpr hNe46]
                        · ftactic =>
                          have hNotLt1 : ¬ (p.toNat < raw.length) := by c0_grind
                          refine ⟨rfl, hLe, hSlLe, hSigLt, hRdgLe,
                            Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) hLsdGe,
                            Int.le_trans hLsdLe (Int.ofNat_le.mpr hLe), ?_⟩
                          dsimp only [st2Ref]; unfold siRefFrac; rw [hSt1Fin]; simp [hNotLt1]
              · intro Je1 hJe1
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                    have hLt : p.toNat < raw.length := by c0_grind
                    have hd0 : d1 = 0 := by assumption
                    apply wp_load_buf_byte_ro hm hRo hLt
                    sym =>
                      fsteps
                      all_goals (ftactic =>
                        first
                        | (rw [si_bv64_add1 (x := p) (by omega)]; omega)
                        | (rw [hd0]; change ((raw.length - p.toNat) * 2 + 0) <
                            (raw.length - p.toNat) * 2 + 1; omega)
                        | exact ⟨rfl, siIntInv_step_stop hInv hd0 (by
                            rw [← si_bv64_byte_load hLt]; c0_grind)⟩
                        | (have hDig : 48 ≤ stepImpByteAt raw p.toNat ∧
                               stepImpByteAt raw p.toNat ≤ 57 := by
                             rw [← si_bv64_byte_load hLt]; c0_grind
                           have hDgEq : (BitVec.setWidth 64 (raw[p.toNat]'hLt).toBitVec -
                             48).toNat =
                               stepImpByteAt raw p.toNat - 48 := by
                             have hb := si_bv64_byte_load hLt; c0_grind
                           have hS := siIntInv_step_dig hMax hInv hd0 hLt hDig hDgEq
                           first
                           | exact ⟨rfl, hS.1 (by assumption) (by assumption)⟩
                           | exact ⟨rfl, hS.2.1 (by assumption) (by assumption)⟩
                           | exact ⟨rfl, hS.2.2.1 (by assumption) (by c0_grind)⟩
                           | exact ⟨rfl, hS.2.2.2.1 (by assumption) (by c0_grind) (by assumption)⟩
                           | exact ⟨rfl, hS.2.2.2.2 (by assumption) (by c0_grind) (by assumption)⟩))
                  all_goals (ftactic =>
                    exact ⟨rfl,
                      by first | exact Or.inl (by c0_grind) | exact Or.inr (by assumption)⟩)
      · intro Js0 hJs0
        sym =>
          fsteps
          · ftactic =>
            have h45 := byte_eq_of_sw hPosLt (v := 45) (by decide) (by assumption)
            have hp1 := si_bv64_add1 (x := posBv) (by omega)
            exact ⟨rfl, by rw [hp1]; simp [pos1N, h45], by simp [neg0, h45]⟩
          · ftactic =>
            have hNe45 := byte_ne_of_sw hPosLt (v := 45) (by decide) (by assumption)
            have h43 := byte_eq_of_sw hPosLt (v := 43) (by decide) (by assumption)
            have hp1 := si_bv64_add1 (x := posBv) (by omega)
            exact ⟨rfl, by rw [hp1]; simp [pos1N, h43],
              by simp [neg0, beq_eq_false_iff_ne.mpr hNe45]⟩
          · ftactic =>
            have hNe45 := byte_ne_of_sw hPosLt (v := 45) (by decide) (by assumption)
            have hNe43 := byte_ne_of_sw hPosLt (v := 43) (by decide) (by assumption)
            exact ⟨rfl,
              by simp [pos1N, beq_eq_false_iff_ne.mpr hNe45, beq_eq_false_iff_ne.mpr hNe43],
              by simp [neg0, beq_eq_false_iff_ne.mpr hNe45]⟩

/-! ## 6. Function 8 (`brep_stepimp_parse_fixed_s6_wp`, EXPORT 1) -/

/-- 8. [EXPORT 1] `brep_stepimp_parse_fixed_s6_wp` -/
public theorem brep_stepimp_parse_fixed_s6_wp (Γ : Env)
    (hInto : Γ.Has "brep_stepimp_parse_fixed_s6_into" brepStepimpParseFixedS6IntoSpec) :
    ∀ xs m Q X, brepStepimpParseFixedS6Spec xs m Q X →
      Func.wp Γ brep_stepimp_parse_fixed_s6.body xs m Q X := by
  dsimp [brep_stepimp_parse_fixed_s6]
  rintro ⟨bufPtr, lenBv, posBv, outValPtr, outEndPtr, ⟨⟩⟩ m Q X hPre
  unfold Func.wp brep_stepimp_parse_fixed_s6_body
  rcases hPre with ⟨hBad, hQ⟩ | ⟨raw, R, hBufNe, hValNe, hEndNe, hLen, hMax, hPosLt, hm, hRo, hPost⟩
  · sym =>
      fsteps_nogrp
      all_goals (ftactic =>
        first
        | exact hQ
        | (exfalso; rcases hBad with h | h | h | h | h
           · exact (by assumption : bufPtr ≠ 0) h
           · exact (by assumption : outValPtr ≠ 0) h
           · exact (by assumption : outEndPtr ≠ 0) h
           · unfold stepImpMaxLen at h; c0_grind
           · c0_grind))
  · have hLt64 := si_maxLen_lt
    sym =>
      fsteps_nogrp
      all_goals (ftactic =>
        first
        | (exfalso; exact hBufNe (by assumption))
        | (exfalso; exact hValNe (by assumption))
        | (exfalso; exact hEndNe (by assumption))
        | (exfalso; unfold stepImpMaxLen at hMax; c0_grind)
        | (have hm1 : (stepImpSlot64 outValPtr ⋆ (stepImpSlot64 outEndPtr ⋆ R)) m := by
             rwa [← sep_assoc]
           apply wp_call_stepimp_parse_fixed_s6_into hInto hLen hm1
             (fun mR hmR => by
               rw [sep_comm] at hmR
               obtain ⟨mBuf, hmBuf, hEq⟩ := sep_extract_eq2 hmR
               have hb := hRo mBuf hmBuf
               exact ⟨hb.1, fun i hi => loadVal_frame hEq (hb.2 i hi)⟩)
             (posBv := posBv)
           · intro hNone m1 hm1'
             dsimp only; rw [stepImpErr]
             sym =>
               fsteps_nogrp
               ftactic =>
                 apply wp_store_slot64 (val := 0#64) hm1'; intro m2 hm2
                 have hm2' : (stepImpSlot64 outEndPtr ⋆ (cell64 outValPtr 0#64 ⋆ R)) m2 := by
                   rwa [← sep_assoc, sep_comm (cell64 outValPtr 0#64), sep_assoc] at hm2
                 apply wp_store_slot64 (val := posBv) hm2'; intro m3 hm3
                 have hm3' : (cell64 outValPtr 0#64 ⋆ cell64 outEndPtr posBv ⋆ R) m3 := by
                   rwa [← sep_assoc, sep_comm (cell64 outEndPtr posBv)] at hm3
                 sym => fsteps_nogrp; ftactic =>
                 rw [hNone] at hPost; exact hPost m3 hm3'
           · intro v en hSome m1 hm1'
             dsimp only
             have hEnLe := stepImp_parse_fixed_s6_core_end_le hSome
             have hEnNe := si_bv64_ofNat_ne_err hEnLe hMax
             sym =>
               fsteps_nogrp
               ftactic =>
                 have hm1'' : (stepImpSlot64 outEndPtr ⋆
                     (cell64 outValPtr (BitVec.ofInt 64 v) ⋆ R)) m1 := by
                   rwa [← sep_assoc, sep_comm (cell64 outValPtr (BitVec.ofInt 64 v)),
                     sep_assoc] at hm1'
                 apply wp_store_slot64 (val := BitVec.ofNat 64 en) hm1''; intro m2 hm2
                 have hm2' : (cell64 outValPtr (BitVec.ofInt 64 v) ⋆
                     cell64 outEndPtr (BitVec.ofNat 64 en) ⋆ R) m2 := by
                   rwa [← sep_assoc, sep_comm (cell64 outEndPtr (BitVec.ofNat 64 en))] at hm2
                 sym => fsteps_nogrp; ftactic =>
                 rw [hSome] at hPost; exact hPost m2 hm2'))

#assert_std3 wp_call_stepimp_scan_exp
#assert_std3 wp_call_stepimp_scale_s6
#assert_std3 wp_call_stepimp_parse_fixed_s6_into
#assert_std3 wp_store_slot64
#assert_std3 wp_store_reg4
#assert_std3 stepImp_parse_fixed_s6_core_end_le
#assert_std3 brep_stepimp_scan_exp_wp
#assert_std3 brep_stepimp_scale_s6_wp
#assert_std3 brep_stepimp_parse_fixed_s6_into_wp
#assert_std3 brep_stepimp_parse_fixed_s6_wp

end LeanQbe.T.Examples.BRep.Proofs
