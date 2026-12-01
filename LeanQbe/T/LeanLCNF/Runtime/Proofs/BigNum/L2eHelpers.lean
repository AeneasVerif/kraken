/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.Base
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_int_len
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_require_scratch
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_load_int
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_int_from_limbs
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_add
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_add_one
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_sub
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_cmp
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_mul
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_divmod
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum.bn_trim
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.L2bHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Mem
import Kraken.Separation

/-!
# Shared Signed `Int` FrameCalc Helpers for `L2e` (`Runtime.Proofs.BigNum.L2eHelpers`)

Pure `BitVec 64` / `limbLenNat` / `Int` sign-and-comparison helpers, `array64` 4-slice
split/join lemmas, and `Γ`-parametric callee WP wrappers shared across the `L2e` FrameCalc
proofs (`lcnf_int_addsub_cmp`, `lcnf_int_muldiv`).

Zero `public section`, zero `public meta import`, zero legacy `LcnfC0*Proof/Spec` imports,
zero hub imports, `framecalc.check = true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open scoped LeanQbe.T.FC

/-! ## 1. `BigNumRtWf`, 4-Way `array64` Split/Join, and `limbLenNat` Bounds -/

public theorem l2e_bigNumRtWf_with_state_len {rt : BitVec 64} {st st' : RtC0State}
    {scr : BitVec 64} {scrLimbs scrLimbs' : List (BitVec 64)}
    (hwf : BigNumRtWf rt st scr scrLimbs)
    (hb' : st'.Bounded48) (hlen : scrLimbs'.length = scrLimbs.length) :
    BigNumRtWf rt st' scr scrLimbs' := by
  rcases hwf with ⟨_, hrt, hne, hmod, hlt, haddr⟩
  refine ⟨hb', hrt, hne, hmod, ?_, ?_⟩ <;> omega

public theorem l2e_array64_join2 (a : BitVec 64) (s1 s2 : List (BitVec 64)) (k : Nat)
    (h1 : s1.length = k) :
    (array64 a s1 ⋆ array64 (a + BitVec.ofNat 64 (8 * k)) s2) = array64 a (s1 ++ s2) := by
  have hle : k ≤ (s1 ++ s2).length := by simp [h1]
  have hs := array64_split2 a (s1 ++ s2) k hle
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
      List.nil_append] at hs
  exact hs.symm

public theorem l2e_array64_split4 (a : BitVec 64) (xs : List (BitVec 64)) (k1 k2 k3 : Nat)
    (h : k1 + k2 + k3 ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k1) ⋆
       array64 (a + BitVec.ofNat 64 (8 * k1)) ((xs.drop k1).take k2) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) ((xs.drop (k1 + k2)).take k3) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) (xs.drop (k1 + k2 + k3))) := by
  have hs1 := array64_split3 a xs k1 k2 (by omega)
  have hs2 := array64_split2 (a + BitVec.ofNat 64 (8 * (k1 + k2))) (xs.drop (k1 + k2)) k3 (by
    rw [List.length_drop]; omega)
  have hadd : a + BitVec.ofNat 64 (8 * (k1 + k2)) + BitVec.ofNat 64 (8 * k3) =
      a + BitVec.ofNat 64 (8 * (k1 + k2 + k3)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hs1, hs2, hadd, List.drop_drop, ← sep_assoc]

public theorem l2e_array64_join4 (a : BitVec 64) (s1 s2 s3 s4 : List (BitVec 64))
    (k1 k2 k3 : Nat) (h1 : s1.length = k1) (h2 : s2.length = k2) (h3 : s3.length = k3) :
    (array64 a s1 ⋆
     array64 (a + BitVec.ofNat 64 (8 * k1)) s2 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) s3 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) s4) =
      array64 a (s1 ++ s2 ++ s3 ++ s4) := by
  have j12 := l2e_array64_join2 a s1 s2 k1 h1
  have j123 := l2e_array64_join2 a (s1 ++ s2) s3 (k1 + k2) (by simp [h1, h2])
  have j1234 := l2e_array64_join2 a (s1 ++ s2 ++ s3) s4 (k1 + k2 + k3) (by
    simp only [List.length_append, h1, h2, h3])
  rw [← j12] at j123
  rw [← j123] at j1234
  exact j1234

public theorem l2e_limbLenNat_add_one_le (n : Nat) :
    limbLenNat (n + 1) ≤ limbLenNat n + 1 := by
  by_cases h : limbLenNat (n + 1) ≤ limbLenNat n + 1
  · exact h
  · have hlt : n < 2 ^ (64 * limbLenNat n) := limbLenNat_lt_pow
    have hpow1 : 2 ^ (64 * limbLenNat n) + 1 ≤ 2 ^ (64 * (limbLenNat n + 1)) := by
      have h1 : 1 ≤ 2 ^ (64 * limbLenNat n) := Nat.one_le_pow _ _ (by decide)
      have h2 : 2 ^ (64 * limbLenNat n) * 2 ≤ 2 ^ (64 * limbLenNat n) * 2 ^ 64 :=
        Nat.mul_le_mul_left _ (by decide)
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]; omega
    have hpow2 := pow_le_of_limbLenNat (n := n + 1) (Nat.succ_pos n)
    have hpow3 := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 64 * (limbLenNat n + 1) ≤ 64 * (limbLenNat (n + 1) - 1) by omega)
    omega

public theorem l2e_limbLenNat_add_le (a b : Nat) :
    limbLenNat (a + b) ≤ max (limbLenNat a) (limbLenNat b) + 1 := by
  by_cases h : limbLenNat (a + b) ≤ max (limbLenNat a) (limbLenNat b) + 1
  · exact h
  · have ha : a < 2 ^ (64 * limbLenNat a) := limbLenNat_lt_pow
    have hb : b < 2 ^ (64 * limbLenNat b) := limbLenNat_lt_pow
    have h1 : 2 ^ (64 * limbLenNat a) ≤ 2 ^ (64 * max (limbLenNat a) (limbLenNat b)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (64 * limbLenNat b) ≤ 2 ^ (64 * max (limbLenNat a) (limbLenNat b)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 * 2 ^ (64 * max (limbLenNat a) (limbLenNat b)) ≤
        2 ^ (64 * (max (limbLenNat a) (limbLenNat b) + 1)) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ (by decide)
    have hpos : 0 < a + b := by
      by_cases h0 : a + b = 0
      · exfalso; rw [h0] at h; simp [limbLenNat] at h
      · omega
    have hpow2 := pow_le_of_limbLenNat (n := a + b) hpos
    have hpow3 := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 64 * (max (limbLenNat a) (limbLenNat b) + 1) ≤ 64 * (limbLenNat (a + b) - 1) by omega)
    omega

public theorem l2e_limbLenNat_mul_le (a b : Nat) :
    limbLenNat (a * b) ≤ limbLenNat a + limbLenNat b := by
  by_cases h : limbLenNat (a * b) ≤ limbLenNat a + limbLenNat b
  · exact h
  · have ha : a < 2 ^ (64 * limbLenNat a) := limbLenNat_lt_pow
    have hb : b < 2 ^ (64 * limbLenNat b) := limbLenNat_lt_pow
    have hmul : a * b < 2 ^ (64 * (limbLenNat a + limbLenNat b)) := by
      have h3 := Nat.mul_lt_mul'' ha hb
      rwa [← Nat.pow_add, ← Nat.mul_add] at h3
    have hpos : 0 < a * b := by
      by_cases h0 : a * b = 0
      · exfalso; rw [h0] at h; simp [limbLenNat] at h
      · omega
    have hpow2 := pow_le_of_limbLenNat (n := a * b) hpos
    have hpow3 := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 64 * (limbLenNat a + limbLenNat b) ≤ 64 * (limbLenNat (a * b) - 1) by omega)
    omega

/-! ## 2. `BitVec 64` Offset & `Int` Sign/Comparison Helpers -/

public theorem l2e_bv64_mul8_add {x : BitVec 64} {n : Nat} (hn : n < 2 ^ 60) :
    x + (8 : BitVec 64) * BitVec.ofNat 64 n = x + BitVec.ofNat 64 (8 * n) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  change (BitVec.toNat 8 * (n % 2 ^ 64)) % 2 ^ 64 = (8 * n) % 2 ^ 64
  rw [show BitVec.toNat (8 : BitVec 64) = 8 by decide, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

public theorem l2e_bv64_bne_lit {a b : BitVec 64} (h : a.toNat ≠ b.toNat) :
    (a == b) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]; intro heq; subst heq; exact h rfl

public theorem l2e_bv64_beq_lit {a b : BitVec 64} (h : a.toNat = b.toNat) :
    (a == b) = true := by
  simp only [beq_iff_eq]; exact BitVec.eq_of_toNat_eq h

public theorem l2e_info_lshr1_and1 {len : Nat} {negBit : BitVec 64}
    (hlen : len < 2 ^ 63) (hneg : negBit = 0#64 ∨ negBit = 1#64) :
    let info := (BitVec.ofNat 64 len <<< 1#64) ||| negBit
    info >>> 1 = BitVec.ofNat 64 len ∧ info &&& (1 : BitVec 64) = negBit := by
  intro info
  have h1 : (1#64 : BitVec 64).toNat = 1 := by decide
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i
    simp only [info, BitVec.shiftLeft_eq', h1,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hi64 : i < 64
    · have hb0 : negBit.getLsbD (1 + i) = false := by
        rcases hneg with rfl | rfl <;> simp
      have hsub : 1 + i - 1 = i := by omega
      simp only [hb0, Bool.or_false, hsub]
      by_cases hi1 : 1 + i < 64
      · simp [hi1, hi64]
      · have hge63 : 63 ≤ i := by omega
        have hbf : (BitVec.ofNat 64 len).getLsbD i = false := by
          rw [BitVec.getLsbD_ofNat]; simp only [hi64, decide_true, Bool.true_and]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlen
            (Nat.pow_le_pow_right (by decide : 0 < 2) hge63))
        simp [hi1, hbf]
    · simp [hi64]
  · rw [show (1 : BitVec 64) = 1#64 from rfl]
    apply BitVec.eq_of_getLsbD_eq; intro i
    simp only [info, BitVec.shiftLeft_eq', h1, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    cases i with
    | zero => rcases hneg with rfl | rfl <;> simp
    | succ k => rcases hneg with rfl | rfl <;> simp

public theorem l2e_int_add_same_sign {aVal bEff : Int} {negA negB : BitVec 64}
    (_ha : aVal ≠ 0) (_hb : bEff ≠ 0)
    (hsa : negA = if aVal < 0 then 1#64 else 0#64)
    (hsb : negB = if bEff < 0 then 1#64 else 0#64) (heq : negA = negB) :
    (aVal + bEff).natAbs = aVal.natAbs + bEff.natAbs ∧ aVal + bEff ≠ 0 ∧
      ((aVal + bEff) < 0 ↔ negA = 1#64) := by
  have hs_iff : aVal < 0 ↔ bEff < 0 := by
    by_cases ha0 : aVal < 0 <;> by_cases hb0 : bEff < 0 <;>
      simp only [ha0, hb0, ↓reduceIte] at hsa hsb
    · exact ⟨fun _ => hb0, fun _ => ha0⟩
    · rw [hsa, hsb] at heq; cases heq
    · rw [hsa, hsb] at heq; cases heq
    · exact ⟨fun h => absurd h ha0, fun h => absurd h hb0⟩
  by_cases ha0 : aVal < 0
  · have hb0 := hs_iff.mp ha0
    have hlt : aVal + bEff < 0 := by omega
    refine ⟨by omega, by omega, ?_⟩
    simp only [hsa, ha0, ↓reduceIte, hlt]
  · have hnb0 : ¬(bEff < 0) := fun h => ha0 (hs_iff.mpr h)
    have hnlt : ¬(aVal + bEff < 0) := by omega
    have hne01 : (0#64 : BitVec 64) ≠ 1#64 := by decide
    refine ⟨by omega, by omega, ?_⟩
    simp only [hsa, ha0, ↓reduceIte, hnlt]
    exact ⟨fun h => False.elim h, fun h => absurd h hne01⟩

public theorem l2e_int_add_opp_sign_gt {aVal bEff : Int} {negA negB : BitVec 64}
    (_ha : aVal ≠ 0) (_hb : bEff ≠ 0)
    (hsa : negA = if aVal < 0 then 1#64 else 0#64)
    (hsb : negB = if bEff < 0 then 1#64 else 0#64) (hne : negA ≠ negB)
    (hgt : bEff.natAbs < aVal.natAbs) :
    (aVal + bEff).natAbs = aVal.natAbs - bEff.natAbs ∧ aVal + bEff ≠ 0 ∧
      ((aVal + bEff) < 0 ↔ negA = 1#64) := by
  have hs_opp : ¬(aVal < 0 ↔ bEff < 0) := by
    intro hiff
    by_cases ha0 : aVal < 0
    · have hb0 := hiff.mp ha0
      simp only [ha0, hb0, ↓reduceIte] at hsa hsb; exact hne (hsa.trans hsb.symm)
    · have hnb0 : ¬(bEff < 0) := fun h => ha0 (hiff.mpr h)
      simp only [ha0, hnb0, ↓reduceIte] at hsa hsb; exact hne (hsa.trans hsb.symm)
  by_cases ha0 : aVal < 0
  · have hnb0 : ¬(bEff < 0) := fun h => hs_opp ⟨fun _ => h, fun _ => ha0⟩
    have hlt : aVal + bEff < 0 := by omega
    refine ⟨by omega, by omega, ?_⟩
    simp only [hsa, ha0, ↓reduceIte, hlt]
  · have hb0 : bEff < 0 := by
      by_cases hb0' : bEff < 0
      · exact hb0'
      · exact False.elim (hs_opp ⟨fun h => absurd h ha0, fun h => absurd h hb0'⟩)
    have hnlt : ¬(aVal + bEff < 0) := by omega
    have hne01 : (0#64 : BitVec 64) ≠ 1#64 := by decide
    refine ⟨by omega, by omega, ?_⟩
    simp only [hsa, ha0, ↓reduceIte, hnlt]
    exact ⟨fun h => False.elim h, fun h => absurd h hne01⟩

@[expose] public def l2e_cmpResult64Int (a b : Int) : BitVec 64 :=
  if a < b then BitVec.ofInt 64 (-1) else if a = b then 0#64 else 1#64

public theorem l2e_cmpResult64Int_of_same_sign {a b : Int} {negA negB : BitVec 64}
    (hsa : negA = if a < 0 then 1#64 else 0#64)
    (hsb : negB = if b < 0 then 1#64 else 0#64) (heq : negA = negB) :
    (if negA ≠ 0#64 then -(cmpResult64 a.natAbs b.natAbs) else cmpResult64 a.natAbs b.natAbs) =
      l2e_cmpResult64Int a b := by
  by_cases ha0 : a < 0
  · have hb0 : b < 0 := by
      by_cases hb0' : b < 0
      · exact hb0'
      · simp only [ha0, hb0', ↓reduceIte] at hsa hsb
        rw [hsa, hsb] at heq; cases heq
    have hna : negA ≠ 0#64 := by simp only [hsa, ha0, ↓reduceIte]; decide
    simp only [hna, ne_eq, not_false_eq_true, ↓reduceIte, cmpResult64, l2e_cmpResult64Int]
    by_cases hab : a < b
    · have h1 : ¬(a.natAbs < b.natAbs) := by omega
      have h2 : b.natAbs < a.natAbs := by omega
      simp [hab, h1, h2]
    · by_cases heq_ab : a = b
      · subst heq_ab; simp
      · have hnat : a.natAbs < b.natAbs := by omega
        simp [hab, heq_ab, hnat]
  · have hnb0 : ¬(b < 0) := by
      intro hb0
      simp only [ha0, hb0, ↓reduceIte] at hsa hsb
      rw [hsa, hsb] at heq; cases heq
    have hna : negA = 0#64 := by simp only [hsa, ha0, ↓reduceIte]
    simp only [hna, ne_eq, not_true_eq_false, ↓reduceIte, cmpResult64, l2e_cmpResult64Int]
    by_cases hab : a < b
    · have hnat : a.natAbs < b.natAbs := by omega
      simp [hab, hnat]
    · by_cases heq_ab : a = b
      · subst heq_ab; simp
      · have h1 : ¬(a.natAbs < b.natAbs) := by omega
        have h2 : b.natAbs < a.natAbs := by omega
        simp [hab, heq_ab, h1, h2]

/-! ## 3. `Γ`-Parametric Callee WP Wrappers -/

public theorem l2e_int_bn_int_len_call_wp {Γ : Env}
    (hIntLen : Γ.Has "bn_int_len" bnIntLenSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {a : BitVec 64}
    {val : Int} {objs : List LcnfObj} {F : Mem 64 → Prop} {m : Mem 64}
    (hrep : intRep a val objs) (hm : (lcnfHeap objs ⋆ F) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (limbLenNat val.natAbs), ())) m) :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "bn_int_len" (Arg.var a, ()) k) m := by
  apply wp_call_of
  apply hIntLen
  exact ⟨val, objs, F, hrep, hm, hk⟩

public theorem l2e_int_bn_require_scratch_call_wp {Γ : Env}
    (hReqScr : Γ.Has "bn_require_scratch" bnRequireScratchSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {rt need scr : BitVec 64}
    {st : RtC0State} {scrLimbs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : BigNumRtWf rt st scr scrLimbs) (hneed : need.toNat ≤ scrLimbs.length)
    (hm : (cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ F) m)
    {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (scr, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "bn_require_scratch"
      (Arg.var rt, Arg.var need, ()) k) m := by
  apply wp_call_of
  apply hReqScr
  refine ⟨scr, BitVec.ofNat 64 scrLimbs.length, F, hwf.2.2.1, ?_, hm, hk⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwf.2.2.2.2.1]
  exact hneed

public theorem l2e_int_bn_load_int_call_wp {Γ : Env}
    (hLoadInt : Γ.Has "bn_load_int" bnLoadIntSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {a dst : BitVec 64}
    {val : Int} {objs : List LcnfObj} {xs : List (BitVec 64)}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hrep : intRep a val objs) (hlen : xs.length = limbLenNat val.natAbs)
    (hm : (lcnfHeap objs ⋆ array64 dst xs ⋆ F) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ xs' m', xs'.length = limbLenNat val.natAbs → limbsVal xs' = val.natAbs →
      (lcnfHeap objs ⋆ array64 dst xs' ⋆ F) m' →
      wp Γ Q X (k (((BitVec.ofNat 64 (limbLenNat val.natAbs) <<< 1#64) |||
        (if val < 0 then 1#64 else 0#64)), ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "bn_load_int"
      (Arg.var a, Arg.var dst, ()) k) m := by
  apply wp_call_of
  apply hLoadInt
  dsimp only [bnLoadIntSpec, vals, Arg.val]
  refine ⟨val, objs, xs, F, hrep, by rw [hlen]; exact Nat.le_refl _, hm, ?_⟩
  intro xs' m' hlen' hval' _ hm'
  have htake : List.take (limbLenNat val.natAbs) xs' = xs' :=
    List.take_of_length_le (by rw [hlen', hlen]; exact Nat.le_refl _)
  rw [htake] at hval'
  exact hk xs' m' (by rw [hlen', hlen]) hval' hm'

public theorem l2e_int_bn_int_from_limbs_call_wp {Γ : Env}
    (hIntFromLimbs : Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {rt buf : BitVec 64} {negArg : Arg Val i64} {n : Nat}
    {st : RtC0State} {xs : List (BitVec 64)} {objs : List LcnfObj}
    {F : Mem 64 → Prop} {m : Mem 64} {z : Int}
    (hn_lt : n < 2 ^ 60) (hn_le : n ≤ xs.length) (hn_max : n ≤ mpzMaxLimbs)
    (hb : st.Bounded48) (htrim : trimLenLoop xs n = n)
    (hval : (if n = 0 then (0 : Int)
      else if negArg.val = 0#64 then (limbsVal (xs.take n) : Int)
      else -(limbsVal (xs.take n) : Int)) = z)
    (halloc : (z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ z) → canAllocBytes st (16 + 8 * n))
    (hm : (rtC0Inv rt st ⋆ array64 buf xs ⋆ lcnfHeap objs ⋆ F) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ res st' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      intRep res z objs' → (∀ o ∈ objs, o ∈ objs') →
      (rtC0Inv rt st' ⋆ array64 buf xs ⋆ lcnfHeap objs' ⋆ F) m' →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
      (Arg.var rt, negArg, Arg.var buf, Arg.var (BitVec.ofNat 64 n), ()) k) m := by
  apply wp_call_of
  apply hIntFromLimbs
  have hnbv : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  cases negArg <;>
  · dsimp only [bnIntFromLimbsSpec, vals, Arg.val] at hval ⊢
    rw [hnbv]
    refine ⟨st, xs, objs, F, hn_le, hn_max, hb, fun hrz => ?_,
      hm, fun res st' objs' m' hpm hrem hb' hrep' hsm hbg hm' => ?_⟩
    · rw [htrim] at hrz ⊢; erw [hval] at hrz; exact halloc hrz
    · rw [htrim] at hrep' hsm hbg
      erw [hval] at hrep' hsm hbg
      have hpres : ∀ o ∈ objs, o ∈ objs' := by
        by_cases hsm_c : -(2 ^ 62 : Int) ≤ z ∧ z < 2 ^ 62
        · rw [hsm hsm_c]; exact fun _ h => h
        · rcases hbg (by omega) with ⟨newObj, _, _, rfl⟩
          exact fun _ h => List.mem_cons_of_mem _ h
      exact hk res st' objs' m' hpm hrem hb' hrep' hpres hm'

public theorem l2e_bn_cmp_call_wp {Γ : Env} (hCmp : Γ.Has "bn_cmp" bnCmpSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {a na b nb : BitVec 64} {aXs bXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (ha : na.toNat ≤ aXs.length) (hb : nb.toNat ≤ bXs.length)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X
      (k (cmpResult64 (limbsVal (aXs.take na.toNat)) (limbsVal (bXs.take nb.toNat)), ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_cmp"
      (Arg.var a, Arg.var na, Arg.var b, Arg.var nb, ()) k) m := by
  apply wp_call_of
  apply hCmp
  exact ⟨aXs, bXs, R, ha, hb, hm, hk⟩

public theorem l2e_bn_add_call_wp {Γ : Env} (hAdd : Γ.Has "bn_add" bnAddSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {a na b nb out : BitVec 64} {aXs bXs outXs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (ha : na.toNat ≤ aXs.length) (hb : nb.toNat ≤ bXs.length)
    (hout : max na.toNat nb.toNat + 1 ≤ outXs.length) (hlt : max na.toNat nb.toNat + 1 < 2 ^ 64)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ outXs' m',
      let sum := limbsVal (aXs.take na.toNat) + limbsVal (bXs.take nb.toNat)
      let tn := limbLenNat sum
      outXs'.length = outXs.length → tn ≤ outXs.length → limbsVal (outXs'.take tn) = sum →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs' ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64 tn, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_add"
      (Arg.var a, Arg.var na, Arg.var b, Arg.var nb, Arg.var out, ()) k) m := by
  apply wp_call_of
  apply hAdd
  exact ⟨aXs, bXs, outXs, R, ha, hb, hout, hlt, hm, hk⟩

public theorem l2e_bn_sub_call_wp {Γ : Env} (hSub : Γ.Has "bn_sub" bnSubSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {a na b nb out : BitVec 64} {aXs bXs outXs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (ha : na.toNat ≤ aXs.length) (hb : nb.toNat ≤ bXs.length) (hout : na.toNat ≤ outXs.length)
    (hle : limbsVal (bXs.take nb.toNat) ≤ limbsVal (aXs.take na.toNat))
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ outXs' m',
      let diff := limbsVal (aXs.take na.toNat) - limbsVal (bXs.take nb.toNat)
      let tn := limbLenNat diff
      outXs'.length = outXs.length → tn ≤ outXs.length → limbsVal (outXs'.take tn) = diff →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs' ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64 tn, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
      (Arg.var a, Arg.var na, Arg.var b, Arg.var nb, Arg.var out, ()) k) m := by
  apply wp_call_of
  apply hSub
  exact ⟨aXs, bXs, outXs, R, ha, hb, hout, hle, hm, hk⟩

public theorem l2e_bn_add_one_call_wp {Γ : Env} (hAddOne : Γ.Has "bn_add_one" bnAddOneSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {a na out : BitVec 64} {aXs outXs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (ha : na.toNat ≤ aXs.length) (hout : na.toNat + 1 ≤ outXs.length) (hlt : na.toNat + 1 < 2 ^ 64)
    (hm : (array64 a aXs ⋆ array64 out outXs ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ outXs' m',
      let sum := limbsVal (aXs.take na.toNat) + 1
      let tn := limbLenNat sum
      outXs'.length = outXs.length → tn ≤ outXs.length → limbsVal (outXs'.take tn) = sum →
      (array64 a aXs ⋆ array64 out outXs' ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64 tn, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_add_one"
      (Arg.var a, Arg.var na, Arg.var out, ()) k) m := by
  apply wp_call_of
  apply hAddOne
  exact ⟨aXs, outXs, R, ha, hout, hlt, hm, hk⟩

public theorem l2e_bn_mul_call_wp {Γ : Env} (hMul : Γ.Has "bn_mul" bnMulSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {a na b nb out : BitVec 64} {aXs bXs outXs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (ha : na.toNat ≤ aXs.length) (hb : nb.toNat ≤ bXs.length)
    (hout : na.toNat + nb.toNat ≤ outXs.length) (hlt : na.toNat + nb.toNat < 2 ^ 64)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ outXs' m',
      let prod := limbsVal (aXs.take na.toNat) * limbsVal (bXs.take nb.toNat)
      let tn := limbLenNat prod
      outXs'.length = outXs.length → tn ≤ outXs.length → limbsVal (outXs'.take tn) = prod →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs' ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64 tn, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_mul"
      (Arg.var a, Arg.var na, Arg.var b, Arg.var nb, Arg.var out, ()) k) m := by
  apply wp_call_of
  apply hMul
  exact ⟨aXs, bXs, outXs, R, ha, hb, hout, hlt, hm, hk⟩

public theorem l2e_bn_divmod_call_wp {Γ : Env} (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {a na b nb q r : BitVec 64} {aXs bXs qXs rXs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hapos : 0 < na.toNat) (hbpos : 0 < nb.toNat)
    (ha : na.toNat ≤ aXs.length) (hb : nb.toNat ≤ bXs.length)
    (hq : na.toNat ≤ qXs.length) (hr : nb.toNat ≤ rXs.length)
    (hnz : bXs[nb.toNat - 1]! ≠ 0#64)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m)
    {k : Tup Val [] → Expr Val Cont rs}
    (hk : ∀ qXs' rXs' m',
      qXs'.length = qXs.length → rXs'.length = rXs.length →
      limbsVal (qXs'.take na.toNat) = limbsVal (aXs.take na.toNat) / limbsVal (bXs.take nb.toNat) →
      limbsVal (rXs'.take nb.toNat) = limbsVal (aXs.take na.toNat) % limbsVal (bXs.take nb.toNat) →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
      (Arg.var a, Arg.var na, Arg.var b, Arg.var nb, Arg.var q, Arg.var r, ()) k) m := by
  apply wp_call_of
  apply hDivMod
  exact ⟨aXs, bXs, qXs, rXs, R, hapos, hbpos, ha, hb, hq, hr, hnz, hm, hk⟩

public theorem l2e_bn_trim_call_wp {Γ : Env} (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {buf n : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : n.toNat ≤ xs.length) (hm : (array64 buf xs ⋆ R) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (trimLenLoop xs n.toNat), ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim"
      (Arg.var buf, Arg.var n, ()) k) m := by
  apply wp_call_of
  apply hTrim
  exact ⟨xs, R, hlen, hm, hk⟩

public theorem l2e_intRep_limbLen_le {w : BitVec 64} {z : Int} {objs : List LcnfObj}
    (h : intRep w z objs) : limbLenNat z.natAbs ≤ mpzMaxLimbs := by
  have hle : ∀ {n k : Nat}, n < 2 ^ (64 * k) → limbLenNat n ≤ k := by
    intro n k hlt
    unfold limbLenNat
    split
    · omega
    · next hnz =>
      have hlog := (Nat.log2_lt hnz).mpr hlt
      have : n.log2 / 64 < k := Nat.div_lt_of_lt_mul (by omega)
      omega
  unfold intRep at h
  split at h
  · have h1 := hle (n := z.natAbs) (k := 1) (by omega)
    unfold mpzMaxLimbs; omega
  · rcases h with ⟨_, obj, _, _, hmpz⟩
    have hlt : z.natAbs < 2 ^ (64 * obj.limbs.length) := by
      rw [← hmpz.2.2.2.2.2.2.2.1]; exact limbsVal_lt_pow obj.limbs
    exact Nat.le_trans (hle hlt) hmpz.2.2.2.2.2.1

end LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
