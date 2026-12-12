/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.LimbHelpers
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNum
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalc.HeadCore

/-!
# Shared Helpers for `L2c` (`Runtime.Proofs.BigNum.L2cHelpers`)

Pure separation, array, `BitVec 64`, `limbLenNat`, and signed-int helpers plus
`Γ`-parametric `*_call_wp` wrappers shared across `bn_nat_pow`, `bn_nat_gcd`,
`lcnf_nat_arith`, and backwards-compatible `Proof3`/`Proof4` compatibility shells.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.LeanLCNF

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

public theorem BigNumRtWf.with_state_len {rt : BitVec 64} {st st' : RtC0State}
    {scr : BitVec 64} {scrLimbs scrLimbs' : List (BitVec 64)}
    (hwf : BigNumRtWf rt st scr scrLimbs)
    (hb' : st'.Bounded48) (hlen : scrLimbs'.length = scrLimbs.length) :
    BigNumRtWf rt st' scr scrLimbs' := by
  rcases hwf with ⟨_, hrt, hne, hmod, hlt, haddr⟩
  refine ⟨hb', hrt, hne, hmod, ?_, ?_⟩ <;> omega

end LeanQbe.T.LeanLCNF

namespace LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofUtil
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib

public theorem sep_cast_ac {P Q : Mem 64 → Prop} {m : Mem 64}
    (h : P m) (heq : P = Q) : Q m :=
  heq ▸ h

local macro "sep_use " t:term : tactic =>
  `(tactic| exact sep_cast_ac $t (by ac_rfl))

/-! ## 1. Array, `limbsVal`, `BitVec 64`, and Representation Helpers -/

public theorem limbsVal_take_append_prefix {xs ys : List (BitVec 64)} {k n v : Nat}
    (hk : k = n) (hle : n ≤ xs.length) (hval : limbsVal (xs.take n) = v) :
    limbsVal ((xs.take k ++ ys).take n) = v := by
  subst hk
  rw [List.take_append_of_le_length (by rw [List.length_take]; omega),
    List.take_take, Nat.min_self]
  exact hval

public theorem array64_join2 (a : BitVec 64) (s1 s2 : List (BitVec 64)) (k : Nat)
    (h1 : s1.length = k) :
    (array64 a s1 ⋆ array64 (a + BitVec.ofNat 64 (8 * k)) s2) = array64 a (s1 ++ s2) := by
  have hs := array64_split2 a (s1 ++ s2) k (by simp [h1])
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
      List.nil_append] at hs
  exact hs.symm

public theorem array64_split4 (a : BitVec 64) (xs : List (BitVec 64)) (k1 k2 k3 : Nat)
    (h : k1 + k2 + k3 ≤ xs.length) :
    array64 a xs =
      (array64 a (xs.take k1) ⋆
       array64 (a + BitVec.ofNat 64 (8 * k1)) ((xs.drop k1).take k2) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) ((xs.drop (k1 + k2)).take k3) ⋆
       array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) (xs.drop (k1 + k2 + k3))) := by
  have hs1 := array64_split3 a xs k1 k2 (by omega)
  have hs2 := array64_split2 (a + BitVec.ofNat 64 (8 * (k1 + k2)))
    (xs.drop (k1 + k2)) k3 (by rw [List.length_drop]; omega)
  have hadd : a + BitVec.ofNat 64 (8 * (k1 + k2)) + BitVec.ofNat 64 (8 * k3) =
      a + BitVec.ofNat 64 (8 * (k1 + k2 + k3)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hs1, hs2, hadd, List.drop_drop, ← sep_assoc]

public theorem array64_join4 (a : BitVec 64) (s1 s2 s3 s4 : List (BitVec 64)) (k1 k2 k3 : Nat)
    (h1 : s1.length = k1) (h2 : s2.length = k2) (h3 : s3.length = k3) :
    (array64 a s1 ⋆ array64 (a + BitVec.ofNat 64 (8 * k1)) s2 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2))) s3 ⋆
     array64 (a + BitVec.ofNat 64 (8 * (k1 + k2 + k3))) s4) =
      array64 a (s1 ++ s2 ++ s3 ++ s4) := by
  have j12 := array64_join2 a s1 s2 k1 h1
  have j123 := array64_join2 a (s1 ++ s2) s3 (k1 + k2) (by simp [h1, h2])
  have j1234 := array64_join2 a (s1 ++ s2 ++ s3) s4 (k1 + k2 + k3)
    (by simp only [List.length_append, h1, h2, h3])
  rw [← j12] at j123; rw [← j123] at j1234; exact j1234

public theorem array64_split_len {a : BitVec 64} {xs : List (BitVec 64)} {k : Nat}
    (hk : k ≤ xs.length) :
    array64 a xs = array64 a (xs.take k) ⋆ array64 (a + BitVec.ofNat 64 (8 * k)) (xs.drop k) := by
  conv => lhs; rw [← List.take_append_drop k xs]
  rw [array64_append, List.length_take_of_le hk]

/-- Computable helper reading `k` consecutive 64-bit limbs from memory for loop measures. -/
@[expose] public def readLimbsVal (m : Mem 64) (p : BitVec 64) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let v := (loadVal m i64 p).getD 0#64
    v.toNat + 2 ^ 64 * readLimbsVal m (p + 8) k

public theorem readLimbsVal_eq_of_array64 :
    ∀ {k : Nat} {p : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64},
      (array64 p xs ⋆ R) m → k ≤ xs.length →
      readLimbsVal m p k = limbsVal (xs.take k)
  | 0, _, _, _, _, _, _ => by simp [readLimbsVal]
  | k + 1, p, xs, R, m, hm, hle => by
    cases xs with
    | nil => simp at hle
    | cons x xs' =>
      rw [array64_cons, sep_assoc] at hm
      have hld : loadVal m i64 p = some x := loadVal_cell64 hm
      have hm' : (array64 (p + 8) xs' ⋆ (cell64 p x ⋆ R)) m := by sep_use hm
      have hrec := readLimbsVal_eq_of_array64 (k := k) (p := p + 8) (xs := xs') hm'
        (by simp at hle; omega)
      simp only [readLimbsVal, List.take_succ_cons, limbsVal_cons, hld, Option.getD_some, hrec]

public theorem bv64_eq_one_iff_natRep_zero {w : BitVec 64} {n : Nat} {objs : List LcnfObj}
    (hn : natRep w n objs) : w = 1#64 ↔ n = 0 := by
  constructor
  · intro hw; subst hw; unfold natRep at hn; split at hn
    · have hto := congrArg BitVec.toNat hn
      simp only [BitVec.toNat_ofNat] at hto
      rw [Nat.mod_eq_of_lt (by omega : 2 * n + 1 < 2 ^ 64)] at hto; omega
    · exfalso; have h0 := hn.1; rw [show (1#64 &&& 1#64) = 1#64 by decide] at h0
      exact absurd h0 (by decide)
  · intro hn0; subst hn0; unfold natRep at hn; simpa using hn

public theorem bv64_eq_three_iff_natRep_one {w : BitVec 64} {n : Nat} {objs : List LcnfObj}
    (hn : natRep w n objs) : w = 3#64 ↔ n = 1 := by
  constructor
  · intro hw; subst hw; unfold natRep at hn; split at hn
    · have hto := congrArg BitVec.toNat hn
      simp only [BitVec.toNat_ofNat] at hto
      rw [Nat.mod_eq_of_lt (by omega : 2 * n + 1 < 2 ^ 64)] at hto; omega
    · exfalso; have h0 := hn.1; rw [show (3#64 &&& 1#64) = 1#64 by decide] at h0
      exact absurd h0 (by decide)
  · intro hn1; subst hn1; unfold natRep at hn; simpa using hn

public theorem preservesMeta_trans {st1 st2 st3 : RtC0State}
    (h1 : st1.PreservesMeta st2) (h2 : st2.PreservesMeta st3) :
    st1.PreservesMeta st3 := by
  rcases h1 with ⟨a1, b1, c1, d1, e1, f1, g1, h1', i1⟩
  rcases h2 with ⟨a2, b2, c2, d2, e2, f2, g2, h2', i2⟩
  exact ⟨a2.trans a1, b2.trans b1, c2.trans c1, d2.trans d1, e2.trans e1,
    f2.trans f1, g2.trans g1, h2'.trans h1', i2.trans i1⟩

public theorem wp_call_ret0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {f : Sym} {as : List Ty} (args : Tup (Arg Val) as)
    (k : Tup Val [] → Expr Val Cont rs) (Pred : Tup Val [] → Mem 64 → Prop) {m : Mem 64}
    (hcall : Γ f as [] (vals args) m (fun r m' => Pred r m') (fun _ _ _ _ => False))
    (hk : ∀ r m', Pred r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f args k) m :=
  ⟨_, _, hcall, fun r m' hr => hk r m' hr, fun _ _ _ _ hx => hx.elim⟩

public theorem limbLenNat_add_one_le (n : Nat) : limbLenNat (n + 1) ≤ limbLenNat n + 1 := by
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

public theorem limbLenNat_add_le (a b : Nat) :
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
      (show 64 * (max (limbLenNat a) (limbLenNat b) + 1) ≤
        64 * (limbLenNat (a + b) - 1) by omega)
    omega

public theorem limbLenNat_mul_le (a b : Nat) :
    limbLenNat (a * b) ≤ limbLenNat a + limbLenNat b := by
  by_cases h : limbLenNat (a * b) ≤ limbLenNat a + limbLenNat b
  · exact h
  · have ha : a < 2 ^ (64 * limbLenNat a) := limbLenNat_lt_pow
    have hb : b < 2 ^ (64 * limbLenNat b) := limbLenNat_lt_pow
    have hmul : a * b < 2 ^ (64 * (limbLenNat a + limbLenNat b)) := by
      have h3 := Nat.mul_lt_mul'' ha hb; rwa [← Nat.pow_add, ← Nat.mul_add] at h3
    have hpos : 0 < a * b := by
      by_cases h0 : a * b = 0
      · exfalso; rw [h0] at h; simp [limbLenNat] at h
      · omega
    have hpow2 := pow_le_of_limbLenNat (n := a * b) hpos
    have hpow3 := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 64 * (limbLenNat a + limbLenNat b) ≤ 64 * (limbLenNat (a * b) - 1) by omega)
    omega

public theorem natRep_small_bits {w : BitVec 64} {n : Nat} {objs : List LcnfObj}
    (hn : natRep w n objs) (hlt : n < 2 ^ 63) :
    (w &&& 1#64) = 1#64 ∧ w >>> 1 = BitVec.ofNat 64 n := by
  unfold natRep at hn; simp only [hlt, ↓reduceIte] at hn; subst hn
  have hlt64 : 2 * n + 1 < 2 ^ 64 := by omega
  constructor
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.and_one_is_mod]
    omega
  · apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ushiftRight]
    simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]; omega

public theorem limbLenNat_add_le_of_mul_lt {x y tn : Nat}
    (hx : 0 < x) (hy : 0 < y) (hxy : x * y < 2 ^ (64 * tn)) :
    limbLenNat x + limbLenNat y ≤ tn + 1 := by
  have hxpow := pow_le_of_limbLenNat hx; have hypow := pow_le_of_limbLenNat hy
  have hmul : 2 ^ (64 * (limbLenNat x - 1) + 64 * (limbLenNat y - 1)) ≤ x * y := by
    rw [Nat.pow_add]; exact Nat.mul_le_mul hxpow hypow
  have hlt_pow : 2 ^ (64 * (limbLenNat x - 1 + (limbLenNat y - 1))) < 2 ^ (64 * tn) := by
    rw [Nat.mul_add]; exact Nat.lt_of_le_of_lt hmul hxy
  have hlt_exp : 64 * (limbLenNat x - 1 + (limbLenNat y - 1)) < 64 * tn :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt_pow
  omega

public theorem limb_last_nonzero_of_limbLenNat {xs : List (BitVec 64)} {n : Nat}
    (hle : n ≤ xs.length) (hpos : 0 < n) (hlen : limbLenNat (limbsVal (xs.take n)) = n) :
    xs[n - 1]! ≠ 0#64 := by
  have htl := limbLenNat_trimLenLoop (xs := xs) (n := n) hle
  rw [hlen] at htl; have hnz := trimLenLoop_nonzero xs n (by omega); rwa [← htl] at hnz

public theorem limbsVal_take_one_set0 {xs : List (BitVec 64)} {v : BitVec 64}
    (hpos : 0 < xs.length) : limbsVal ((xs.set 0 v).take 1) = v.toNat := by
  cases xs with
  | nil => simp at hpos
  | cons _ _ => simp [List.set, limbsVal]

public theorem limbsVal_msb_nz {xs : List (BitVec 64)} {n : Nat}
    (hn0 : 0 < n) (hn : n ≤ xs.length) (hval : limbLenNat (limbsVal (xs.take n)) = n) :
    xs[n - 1]! ≠ 0#64 :=
  limb_last_nonzero_of_limbLenNat hn hn0 hval

public theorem bv64_ult_ofNat_false {a b : Nat}
    (_ha : a < 2 ^ 64) (_hb : b < 2 ^ 64) (h : b ≤ a) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt _ha, Nat.mod_eq_of_lt _hb]
  simp [h]

public theorem bv64_ult_ofNat_true {a b : Nat}
    (_ha : a < 2 ^ 64) (_hb : b < 2 ^ 64) (h : a < b) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true := by
  rw [BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt _ha, Nat.mod_eq_of_lt _hb]
  simp [h]

public theorem bv64_beq0_ofNat_false {a : Nat} (ha : a < 2 ^ 64) (hpos : 0 < a) :
    (BitVec.ofNat 64 a == 0#64) = false := by
  apply Bool.eq_false_iff.mpr; intro h
  have ht := congrArg BitVec.toNat (beq_iff_eq.mp h)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at ht; exact Nat.ne_of_gt hpos ht

public theorem bv64_mul_off_eq (scr : BitVec 64) (k n m : Nat) (_hn : n < 2 ^ 64)
    (hk : k = 8 * m) :
    scr + BitVec.ofNat 64 k * BitVec.ofNat 64 n = scr + BitVec.ofNat 64 (8 * (m * n)) := by
  subst hk; congr 1; rw [← BitVec.ofNat_mul, Nat.mul_assoc]

public theorem objs_mem_of_from_limbs {val : Nat} {objs objs' : List LcnfObj}
    {P1 P2 : LcnfObj → Prop}
    (hsmall : val < 2 ^ 63 → objs' = objs)
    (hbig : 2 ^ 63 ≤ val → ∃ newObj, P1 newObj ∧ P2 newObj ∧ objs' = newObj :: objs) :
    ∀ o ∈ objs, o ∈ objs' := by
  intro o ho; by_cases hlt : val < 2 ^ 63
  · rw [hsmall hlt]; exact ho
  · obtain ⟨newObj, _, _, rfl⟩ := hbig (by omega); exact List.mem_cons_of_mem newObj ho

public theorem allFns_of_mem {P : Fn → Prop} : (fs : List Fn) → (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | f :: _, h => ⟨h f List.mem_cons_self, allFns_of_mem _ (fun g hg =>
    h g (List.mem_cons_of_mem _ hg))⟩

public theorem info_lshr1_and1 {len : Nat} {negBit : BitVec 64}
    (hlen : len < 2 ^ 63) (hneg : negBit = 0#64 ∨ negBit = 1#64) :
    let info := (BitVec.ofNat 64 len <<< 1#64) ||| negBit
    info >>> 1 = BitVec.ofNat 64 len ∧ info &&& (1 : BitVec 64) = negBit := by
  intro info
  have h1 : (1#64 : BitVec 64).toNat = 1 := by decide
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i
    simp only [info, BitVec.shiftLeft_eq', h1, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hi64 : i < 64
    · have hb0 : negBit.getLsbD (1 + i) = false := by rcases hneg with rfl | rfl <;> simp
      have hsub : 1 + i - 1 = i := by omega
      simp only [hb0, Bool.or_false, hsub]
      by_cases hi1 : 1 + i < 64
      · simp [hi1, hi64]
      · have hbf : (BitVec.ofNat 64 len).getLsbD i = false := by
          rw [BitVec.getLsbD_ofNat]; simp only [hi64, decide_true, Bool.true_and]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlen
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 63 ≤ i)))
        simp [hi1, hbf]
    · simp [hi64]
  · rw [show (1 : BitVec 64) = 1#64 from rfl]
    apply BitVec.eq_of_getLsbD_eq; intro i
    simp only [info, BitVec.shiftLeft_eq', h1, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    cases i <;> rcases hneg with rfl | rfl <;> simp

public theorem bv64_mul8_add {x : BitVec 64} {n : Nat} (hn : n < 2 ^ 60) :
    x + (8 : BitVec 64) * BitVec.ofNat 64 n = x + BitVec.ofNat 64 (8 * n) := by
  congr 1; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  change (BitVec.toNat 8 * (n % 2 ^ 64)) % 2 ^ 64 = (8 * n) % 2 ^ 64
  rw [show BitVec.toNat (8 : BitVec 64) = 8 by decide, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

public theorem int_add_same_sign {aVal bEff : Int} {negA negB : BitVec 64}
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
  · have hb0 := hs_iff.mp ha0; have hlt : aVal + bEff < 0 := by omega
    refine ⟨by omega, by omega, ?_⟩; simp only [hsa, ha0, ↓reduceIte, hlt]
  · have hnb0 : ¬(bEff < 0) := fun h => ha0 (hs_iff.mpr h)
    have hnlt : ¬(aVal + bEff < 0) := by omega
    refine ⟨by omega, by omega, ?_⟩; simp only [hsa, ha0, ↓reduceIte, hnlt]
    exact ⟨False.elim, fun h => absurd h (by decide : (0#64 : BitVec 64) ≠ 1#64)⟩

public theorem int_add_opp_sign_gt {aVal bEff : Int} {negA negB : BitVec 64}
    (_ha : aVal ≠ 0) (_hb : bEff ≠ 0)
    (hsa : negA = if aVal < 0 then 1#64 else 0#64)
    (hsb : negB = if bEff < 0 then 1#64 else 0#64) (hne : negA ≠ negB)
    (hgt : bEff.natAbs < aVal.natAbs) :
    (aVal + bEff).natAbs = aVal.natAbs - bEff.natAbs ∧ aVal + bEff ≠ 0 ∧
      ((aVal + bEff) < 0 ↔ negA = 1#64) := by
  have hs_opp : ¬(aVal < 0 ↔ bEff < 0) := by
    intro hiff; by_cases ha0 : aVal < 0
    · have hb0 := hiff.mp ha0; simp only [ha0, hb0, ↓reduceIte] at hsa hsb
      exact hne (hsa.trans hsb.symm)
    · have hnb0 : ¬(bEff < 0) := fun h => ha0 (hiff.mpr h)
      simp only [ha0, hnb0, ↓reduceIte] at hsa hsb; exact hne (hsa.trans hsb.symm)
  by_cases ha0 : aVal < 0
  · have hnb0 : ¬(bEff < 0) := fun h => hs_opp ⟨fun _ => h, fun _ => ha0⟩
    have hlt : aVal + bEff < 0 := by omega
    refine ⟨by omega, by omega, ?_⟩; simp only [hsa, ha0, ↓reduceIte, hlt]
  · have hb0 : bEff < 0 := by
      by_cases hb0' : bEff < 0; exact hb0'
      exact False.elim (hs_opp ⟨fun h => absurd h ha0, fun h => absurd h hb0'⟩)
    have hnlt : ¬(aVal + bEff < 0) := by omega
    refine ⟨by omega, by omega, ?_⟩; simp only [hsa, ha0, ↓reduceIte, hnlt]
    exact ⟨False.elim, fun h => absurd h (by decide : (0#64 : BitVec 64) ≠ 1#64)⟩

@[expose] public def cmpResult64Int (a b : Int) : BitVec 64 :=
  if a < b then BitVec.ofInt 64 (-1) else if a = b then 0#64 else 1#64

public theorem cmpResult64Int_of_same_sign {a b : Int} {negA negB : BitVec 64}
    (hsa : negA = if a < 0 then 1#64 else 0#64)
    (hsb : negB = if b < 0 then 1#64 else 0#64) (heq : negA = negB) :
    (if negA ≠ 0#64 then -(cmpResult64 a.natAbs b.natAbs) else cmpResult64 a.natAbs b.natAbs) =
      cmpResult64Int a b := by
  by_cases ha0 : a < 0
  · have hb0 : b < 0 := by
      by_cases hb0' : b < 0; exact hb0'
      simp only [ha0, hb0', ↓reduceIte] at hsa hsb; rw [hsa, hsb] at heq; cases heq
    have hna : negA ≠ 0#64 := by simp only [hsa, ha0, ↓reduceIte]; decide
    simp only [hna, ne_eq, not_false_eq_true, ↓reduceIte, cmpResult64, cmpResult64Int]
    by_cases hab : a < b
    · have h1 : ¬(a.natAbs < b.natAbs) := by omega
      have h2 : b.natAbs < a.natAbs := by omega
      simp [hab, h1, h2]
    · by_cases heq_ab : a = b
      · subst heq_ab; simp
      · have hnat : a.natAbs < b.natAbs := by omega
        simp [hab, heq_ab, hnat]
  · have hnb0 : ¬(b < 0) := by
      intro hb0; simp only [ha0, hb0, ↓reduceIte] at hsa hsb; rw [hsa, hsb] at heq; cases heq
    have hna : negA = 0#64 := by simp only [hsa, ha0, ↓reduceIte]
    simp only [hna, ne_eq, not_true_eq_false, ↓reduceIte, cmpResult64, cmpResult64Int]
    by_cases hab : a < b
    · simp [hab, show a.natAbs < b.natAbs by omega]
    · by_cases heq_ab : a = b
      · subst heq_ab; simp
      · have h1 : ¬(a.natAbs < b.natAbs) := by omega
        have h2 : b.natAbs < a.natAbs := by omega
        simp [hab, heq_ab, h1, h2]

public theorem natRep_and_one_eq_zero_iff {a : BitVec 64} {n : Nat} {objs : List LcnfObj}
    (h : natRep a n objs) : (a &&& 1#64) = 0#64 ↔ 2 ^ 63 ≤ n := by
  dsimp only [natRep] at h
  by_cases hn : n < 2 ^ 63
  · simp only [hn, ↓reduceIte] at h; subst h
    have heq : BitVec.ofNat 64 (2 * n + 1) &&& 1#64 = 1#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp [Nat.and_two_pow_sub_one_eq_mod (2 * n + 1) 1]
    exact ⟨fun h0 => by rw [heq] at h0; exact absurd h0 (by simp), fun hge => by omega⟩
  · simp only [hn, ↓reduceIte] at h; exact ⟨fun _ => by omega, fun _ => h.1⟩

public theorem natRep_small_shr1_nat {a : BitVec 64} {n : Nat} {objs : List LcnfObj}
    (h : natRep a n objs) (hn : n < 2 ^ 63) : a >>> (1 : Nat) = BitVec.ofNat 64 n := by
  dsimp only [natRep] at h; simp only [hn, ↓reduceIte] at h; subst h
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]; omega

public theorem mpzMeta_arrSize_nat (o : LcnfObj) (hc : o.cap < 2 ^ 32) (ha : o.arrSize < 2 ^ 32) :
    o.mpzMeta >>> (32 : Nat) = BitVec.ofNat 64 o.arrSize :=
  LcnfObj.mpzMeta_arrSize o hc ha

public theorem bv64_encodeNat {n : Nat} (hn : n < 2 ^ 63) :
    ((BitVec.ofNat 64 n <<< 1#64) ||| 1#64) = BitVec.ofNat 64 (2 * n + 1) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
  have hshl : (BitVec.ofNat 64 n <<< (1#64 : BitVec 64)).toNat = 2 * n := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : n * 2 < 2 ^ 64)]; omega
  rw [hshl, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega) : 1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * n + 1 < 2 ^ 64)]
  apply Nat.eq_of_testBit_eq; intro i; cases i with
  | zero => simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
  | succ k =>
    have hpow : 1 < 2 ^ (k + 1) := Nat.one_lt_two_pow (by omega)
    have h1 : (1 : Nat).testBit (k + 1) = false := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hpow]
    have h2 : (2 * n).testBit (k + 1) = n.testBit k := by rw [Nat.testBit_succ]; simp
    have h3 : (2 * n + 1).testBit (k + 1) = n.testBit k := by
      rw [Nat.testBit_succ, show (2 * n + 1) / 2 = n by omega]
    simp [h1, h2, h3]

public theorem cmpResult64_eq0_iff (x y : Nat) : (cmpResult64 x y == 0#64) = true ↔ x = y := by
  dsimp only [cmpResult64]; by_cases h1 : x < y <;> by_cases h2 : x > y <;> simp [h1, h2] <;> omega

public theorem cmpResult64_slt0_iff (x y : Nat) : (cmpResult64 x y).slt 0#64 = true ↔ x < y := by
  dsimp only [cmpResult64]; by_cases h1 : x < y <;> by_cases h2 : x > y <;> simp [h1, h2]

public theorem cmpResult64_sle0_iff (x y : Nat) : (cmpResult64 x y).sle 0#64 = true ↔ x ≤ y := by
  dsimp only [cmpResult64]; by_cases h1 : x < y <;> by_cases h2 : x > y <;> simp [h1, h2] <;> omega

public theorem bv64_mul8_of_lt (k : Nat) (hk : 8 * k < 2 ^ 64) :
    (8 : BitVec 64) * BitVec.ofNat 64 k = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mod_eq_of_lt hk]

public theorem bv64_ne0_of_pos_lt {n : Nat} (hpos : 0 < n) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  apply Bool.eq_false_iff.mpr; intro ht
  have := BitVec.toNat_eq.mp (beq_iff_eq.mp ht)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, show (0#64 : BitVec 64).toNat = 0 from rfl] at this
  omega

public theorem bv64_ult_max_false {n : Nat} (hn : n ≤ mpzMaxLimbs) :
    (33554429#64 : BitVec 64).ult (BitVec.ofNat 64 n) = false := by
  apply Bool.eq_false_iff.mpr; intro ht
  have hlt : (33554429#64 : BitVec 64).toNat < (BitVec.ofNat 64 n).toNat := of_decide_eq_true ht
  rw [show (33554429#64 : BitVec 64).toNat = 33554429 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold mpzMaxLimbs at hn; omega)] at hlt
  unfold mpzMaxLimbs at hn; omega

public theorem nat_op123_toNat_ne17 {op : Nat} (hop : op ∈ [1, 2, 3, 4, 5]) : op ≠ 17 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop; omega

public theorem nat_op123_toNat_ne6 {op : Nat} (hop : op ∈ [1, 2, 3, 4, 5]) : op ≠ 6 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop; omega

public theorem nat_op123_toNat_ne7 {op : Nat} (hop : op ∈ [1, 2, 3, 4, 5]) : op ≠ 7 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop; omega

public theorem nat_op123_toNat_ne8 {op : Nat} (hop : op ∈ [1, 2, 3, 4, 5]) : op ≠ 8 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop; omega

/-! ## 2. `Γ`-Parametric `jnz` and `*_call_wp` Wrappers + Exposed Prop Abbrevs -/

public abbrev L2cJnzTrue : Prop :=
  ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Bool} {t e : Expr Val Cont rs},
    c = true → wp Γ Q X t m → wp Γ Q X (Expr.jnz (Arg.var c) t e) m

public abbrev L2cJnzFalse : Prop :=
  ∀ {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Bool} {t e : Expr Val Cont rs},
    c = false → wp Γ Q X e m → wp Γ Q X (Expr.jnz (Arg.var c) t e) m

public abbrev L2cWpJnzTrue (Γ : Env) : Prop :=
  ∀ {rs : List Ty} {Q : Post rs} {X : XPost} {c : Bool} {e1 e2 : Expr Val Cont rs} {m : Mem 64},
    c = true → wp Γ Q X e1 m → wp Γ Q X (Expr.jnz (Arg.var c) e1 e2) m

public abbrev L2cWpJnzFalse (Γ : Env) : Prop :=
  ∀ {rs : List Ty} {Q : Post rs} {X : XPost} {c : Bool} {e1 e2 : Expr Val Cont rs} {m : Mem 64},
    c = false → wp Γ Q X e2 m → wp Γ Q X (Expr.jnz (Arg.var c) e1 e2) m

public theorem l2c_jnz_true : L2cJnzTrue := by
  intro Γ rs Q X m c t e hc ht; rw [wp_jnz]; exact ⟨fun _ => ht, fun h => by rw [hc] at h; cases h⟩

public theorem l2c_jnz_false : L2cJnzFalse := by
  intro Γ rs Q X m c t e hc he; rw [wp_jnz]
  exact ⟨(fun h => by rw [hc] at h; cases h), (fun _ => he)⟩

public theorem l2c_wp_jnz_true (Γ : Env) : L2cWpJnzTrue Γ :=
  fun hc h => wp_jnz_of (fun _ => h) (fun hf => by
    change _ = false at hf; rw [hc] at hf; exact absurd hf (by decide))

public theorem l2c_wp_jnz_false (Γ : Env) : L2cWpJnzFalse Γ :=
  fun hc h => wp_jnz_of (fun ht => by
    change _ = true at ht; rw [hc] at ht; exact absurd ht (by decide)) (fun _ => h)

public theorem bn_nat_len_call_wp (Γ : Env) (hCallee : Γ.Has "bn_nat_len" bnNatLenSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {a : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    {val : Nat} {objs : List LcnfObj} {R : Mem 64 → Prop}
    (hrep : natRep a val objs) (hm : (lcnfHeap objs ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (limbLenNat val), ())) m) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64]) "bn_nat_len" (Arg.var a, ()) k) m := by
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hCallee; exact ⟨val, objs, R, hrep, hm, hk⟩

public theorem bn_require_scratch_call_wp (Γ : Env)
    (hCallee : Γ.Has "bn_require_scratch" bnRequireScratchSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {rt need scr cap : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    {R : Mem 64 → Prop} (hscr0 : scr ≠ 0#64) (hneed : need.toNat ≤ cap.toNat)
    (hm : (cell64 (rt + 33672#64) scr ⋆ cell64 (rt + 33680#64) cap ⋆ R) m)
    (hk : wp Γ Q X (k (scr, ())) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := [i64]) "bn_require_scratch"
        (Arg.var rt, Arg.var need, ()) k) m := by
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hCallee
  exact ⟨scr, cap, R, hscr0, hneed, hm, hk⟩

public abbrev BnLoadNatCallWp (Γ : Env) : Prop :=
  ∀ {rs : List Ty} {Q : Post rs} {X : XPost}
    {a dst : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    {val : Nat} {objs : List LcnfObj} {dstXs : List (BitVec 64)} {R : Mem 64 → Prop},
    natRep a val objs → limbLenNat val ≤ dstXs.length →
    (lcnfHeap objs ⋆ array64 dst dstXs ⋆ R) m →
    (∀ dstXs' m',
      dstXs'.length = dstXs.length →
      limbsVal (dstXs'.take (limbLenNat val)) = val →
      dstXs'.drop (limbLenNat val) = dstXs.drop (limbLenNat val) →
      (lcnfHeap objs ⋆ array64 dst dstXs' ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64 (limbLenNat val), ())) m') →
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := [i64]) "bn_load_nat" (Arg.var a, Arg.var dst,
        ()) k) m

public theorem bn_load_nat_call_wp (Γ : Env) (hCallee : Γ.Has "bn_load_nat" bnLoadNatSpec) :
    BnLoadNatCallWp Γ := by
  intro rs Q X a dst k m val objs dstXs R hrep hlen hm hk
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hCallee
  exact ⟨val, objs, dstXs, R, hrep, hlen, hm, hk⟩

public abbrev BnNatFromLimbsCallWp (Γ : Env) : Prop :=
  ∀ {rs : List Ty} {Q : Post rs} {X : XPost}
    {rt buf n : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    {st : RtC0State} {bufXs : List (BitVec 64)} {objs : List LcnfObj} {R : Mem 64 → Prop},
    n.toNat ≤ bufXs.length → n.toNat ≤ mpzMaxLimbs → st.Bounded48 →
    (2 ^ 63 ≤ limbsVal (bufXs.take n.toNat) →
      st.hasFree (16 + 8 * trimLenLoop bufXs n.toNat) ∨
        16 + 8 * trimLenLoop bufXs n.toNat ≤ st.rem) →
    (rtC0Inv rt st ⋆ array64 buf bufXs ⋆ lcnfHeap objs ⋆ R) m →
    (∀ p st' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      natRep p (limbsVal (bufXs.take n.toNat)) objs' →
      (limbsVal (bufXs.take n.toNat) < 2 ^ 63 → objs' = objs) →
      (2 ^ 63 ≤ limbsVal (bufXs.take n.toNat) →
        ∃ newObj, newObj.addr = p ∧
          mpzNatCanon newObj (limbsVal (bufXs.take n.toNat)) ∧ objs' = newObj :: objs) →
      (rtC0Inv rt st' ⋆ array64 buf bufXs ⋆ lcnfHeap objs' ⋆ R) m' →
      wp Γ Q X (k (p, ())) m') →
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_nat_from_limbs"
        (Arg.var rt, Arg.var buf, Arg.var n, ()) k) m

public theorem bn_nat_from_limbs_call_wp (Γ : Env)
    (hCallee : Γ.Has "bn_nat_from_limbs" bnNatFromLimbsSpec) : BnNatFromLimbsCallWp Γ := by
  intro rs Q X rt buf n k m st bufXs objs R hlen hmax hb halloc hm hk
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hCallee
  exact ⟨st, bufXs, objs, R, hlen, hmax, hb, halloc, hm, hk⟩

public theorem l2c_bn_copy_call_wp (Γ : Env) (hCallee : Γ.Has "bn_copy" bnCopySpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {dst src n : BitVec 64} {k : Tup Val [] → Expr Val Cont rs} {m : Mem 64}
    {dstXs srcXs : List (BitVec 64)} {R : Mem 64 → Prop}
    (hd : n.toNat ≤ dstXs.length) (hs : n.toNat ≤ srcXs.length)
    (hm : (array64 dst dstXs ⋆ array64 src srcXs ⋆ R) m)
    (hk : ∀ m',
      (array64 dst (srcXs.take n.toNat ++ dstXs.drop n.toNat) ⋆ array64 src srcXs ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := []) "bn_copy" (Arg.var dst, Arg.var src, Arg.var n,
        ()) k) m := by
  apply wp_call_of (Γ := Γ) (bs := []); apply hCallee; exact ⟨dstXs, srcXs, R, hd, hs, hm, hk⟩

public theorem bn_mul_call_wp (Γ : Env) (hCallee : Γ.Has "bn_mul" bnMulSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {a na b nb out : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    {aXs bXs outXs : List (BitVec 64)} {R : Mem 64 → Prop}
    (ha : na.toNat ≤ aXs.length) (hb : nb.toNat ≤ bXs.length)
    (hout : na.toNat + nb.toNat ≤ outXs.length) (hlt : na.toNat + nb.toNat < 2 ^ 64)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs ⋆ R) m)
    (hk : ∀ outXs' m',
      outXs'.length = outXs.length →
      limbLenNat (limbsVal (aXs.take na.toNat) * limbsVal (bXs.take nb.toNat)) ≤ outXs.length →
      limbsVal (outXs'.take (limbLenNat (limbsVal (aXs.take na.toNat) * limbsVal
        (bXs.take nb.toNat)))) =
        limbsVal (aXs.take na.toNat) * limbsVal (bXs.take nb.toNat) →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs' ⋆ R) m' →
      wp Γ Q X
        (k (BitVec.ofNat 64 (limbLenNat (limbsVal (aXs.take na.toNat) * limbsVal
          (bXs.take nb.toNat))), ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_mul"
        (Arg.var a, Arg.var na, Arg.var b, Arg.var nb, Arg.var out, ()) k) m := by
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hCallee
  exact ⟨aXs, bXs, outXs, R, ha, hb, hout, hlt, hm, hk⟩

public theorem bn_cmp_call_wp (Γ : Env) (hCallee : Γ.Has "bn_cmp" bnCmpSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {a na b nb : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    {aXs bXs : List (BitVec 64)} {R : Mem 64 → Prop}
    (ha : na.toNat ≤ aXs.length) (hb : nb.toNat ≤ bXs.length)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ R) m)
    (hk : wp Γ Q X
      (k (cmpResult64 (limbsVal (aXs.take na.toNat)) (limbsVal (bXs.take nb.toNat)), ())) m) :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_cmp"
        (Arg.var a, Arg.var na, Arg.var b, Arg.var nb, ()) k) m := by
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hCallee; exact ⟨aXs, bXs, R, ha, hb, hm, hk⟩

public theorem bn_divmod_call_wp (Γ : Env) (hCallee : Γ.Has "bn_divmod" bnDivModSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {a na b nb q r : BitVec 64} {k : Tup Val [] → Expr Val Cont rs} {m : Mem 64}
    {aXs bXs qXs rXs : List (BitVec 64)} {R : Mem 64 → Prop}
    (hapos : 0 < na.toNat) (hbpos : 0 < nb.toNat)
    (ha : na.toNat ≤ aXs.length) (hb : nb.toNat ≤ bXs.length)
    (hq : na.toNat ≤ qXs.length) (hr : nb.toNat ≤ rXs.length)
    (hnz : bXs[nb.toNat - 1]! ≠ 0#64)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs ⋆ array64 r rXs ⋆ R) m)
    (hk : ∀ qXs' rXs' m',
      qXs'.length = qXs.length → rXs'.length = rXs.length →
      limbsVal (qXs'.take na.toNat) = limbsVal (aXs.take na.toNat) / limbsVal (bXs.take nb.toNat) →
      limbsVal (rXs'.take nb.toNat) = limbsVal (aXs.take na.toNat) % limbsVal (bXs.take nb.toNat) →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 q qXs' ⋆ array64 r rXs' ⋆ R) m' →
      wp Γ Q X (k ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
        (Arg.var a, Arg.var na, Arg.var b, Arg.var nb, Arg.var q, Arg.var r, ()) k) m := by
  apply wp_call_of (Γ := Γ) (bs := []); apply hCallee
  exact ⟨aXs, bXs, qXs, rXs, R, hapos, hbpos, ha, hb, hq, hr, hnz, hm, hk⟩

public abbrev BnTrimCallWp (Γ : Env) : Prop :=
  ∀ {rs : List Ty} {Q : Post rs} {X : XPost}
    {buf n : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    {xs : List (BitVec 64)} {R : Mem 64 → Prop},
    n.toNat ≤ xs.length → (array64 buf xs ⋆ R) m →
    wp Γ Q X (k (BitVec.ofNat 64 (trimLenLoop xs n.toNat), ())) m →
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i64]) "bn_trim" (Arg.var buf, Arg.var n,
      ()) k) m

public theorem bn_trim_call_wp (Γ : Env) (hCallee : Γ.Has "bn_trim" bnTrimSpec) :
    BnTrimCallWp Γ := by
  intro rs Q X buf n k m xs R hlen hm hk
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hCallee; exact ⟨xs, R, hlen, hm, hk⟩

public abbrev LcnfNatAllocImm1CallWp (Γ : Env) : Prop :=
  ∀ {rs : List Ty} {Q : Post rs} {X : XPost}
    {rt : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    {st : RtC0State} {R : Mem 64 → Prop},
    st.Bounded48 → (st.hasFree 24 ∨ 24 ≤ st.rem) → (rtC0Inv rt st ⋆ R) m →
    (∀ p st' m',
      let obj : LcnfObj :=
        { addr := p, rc := 1#32, csSz := 24, other := 0,
          tag := mpzTag, cap := 1, arrSize := 1, limbs := [0#64] }
      obj.Wf → (p &&& 1#64) = 0#64 → st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      (rtC0Inv rt st' ⋆ lcnfObjMem obj ⋆ R) m' → wp Γ Q X (k (p, ())) m') →
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := [i64]) "lcnf_nat_alloc" (Arg.var rt, Arg.imm 1,
        ()) k) m

public theorem lcnf_nat_alloc_imm1_call_wp (Γ : Env)
    (hCallee : Γ.Has "lcnf_nat_alloc" lcnfNatAllocSpec) : LcnfNatAllocImm1CallWp Γ := by
  intro rs Q X rt k m st R hb halloc hm hk
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hCallee
  have hmax : (1#64).toNat ≤ mpzMaxLimbs := by decide
  dsimp only [lcnfNatAllocSpec]
  refine ⟨st, R, hmax, hb, ?_, hm, ?_⟩
  · simpa using halloc
  · intro p st' m' hwf hp hmst hrem hb' hmem
    exact hk p st' m' (by simpa using hwf) hp hmst hrem hb' (by simpa using hmem)

public theorem bn_add_call_wp (Γ : Env) (hCallee : Γ.Has "bn_add" bnAddSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {a na b nb out : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    {aXs bXs outXs : List (BitVec 64)} {R : Mem 64 → Prop}
    (ha : na.toNat ≤ aXs.length) (hb : nb.toNat ≤ bXs.length)
    (hout : max na.toNat nb.toNat + 1 ≤ outXs.length) (hlt : max na.toNat nb.toNat + 1 < 2 ^ 64)
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs ⋆ R) m)
    (hk : ∀ outXs' m',
      let sum := limbsVal (aXs.take na.toNat) + limbsVal (bXs.take nb.toNat)
      let tn := limbLenNat sum
      outXs'.length = outXs.length → tn ≤ outXs.length → limbsVal (outXs'.take tn) = sum →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs' ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64 tn, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_add"
        (Arg.var a, Arg.var na, Arg.var b, Arg.var nb, Arg.var out, ()) k) m := by
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hCallee
  exact ⟨aXs, bXs, outXs, R, ha, hb, hout, hlt, hm, hk⟩

public theorem bn_sub_call_wp (Γ : Env) (hCallee : Γ.Has "bn_sub" bnSubSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {a na b nb out : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    {aXs bXs outXs : List (BitVec 64)} {R : Mem 64 → Prop}
    (ha : na.toNat ≤ aXs.length) (hb : nb.toNat ≤ bXs.length) (hout : na.toNat ≤ outXs.length)
    (hle : limbsVal (bXs.take nb.toNat) ≤ limbsVal (aXs.take na.toNat))
    (hm : (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs ⋆ R) m)
    (hk : ∀ outXs' m',
      let diff := limbsVal (aXs.take na.toNat) - limbsVal (bXs.take nb.toNat)
      let tn := limbLenNat diff
      outXs'.length = outXs.length → tn ≤ outXs.length → limbsVal (outXs'.take tn) = diff →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs' ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64 tn, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_sub"
        (Arg.var a, Arg.var na, Arg.var b, Arg.var nb, Arg.var out, ()) k) m := by
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hCallee
  exact ⟨aXs, bXs, outXs, R, ha, hb, hout, hle, hm, hk⟩

public theorem bn_sub_one_call_wp (Γ : Env) (hCallee : Γ.Has "bn_sub_one" bnSubOneSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {a na out : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    {aXs outXs : List (BitVec 64)} {R : Mem 64 → Prop}
    (ha : na.toNat ≤ aXs.length) (hout : na.toNat ≤ outXs.length)
    (hpos : na.toNat = 0 ∨ 1 ≤ limbsVal (aXs.take na.toNat))
    (hm : (array64 a aXs ⋆ array64 out outXs ⋆ R) m)
    (hk : ∀ outXs' m',
      let diff := limbsVal (aXs.take na.toNat) - 1
      let tn := limbLenNat diff
      outXs'.length = outXs.length → tn ≤ outXs.length → limbsVal (outXs'.take tn) = diff →
      (array64 a aXs ⋆ array64 out outXs' ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64 tn, ())) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_sub_one"
        (Arg.var a, Arg.var na, Arg.var out, ()) k) m := by
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hCallee
  exact ⟨aXs, outXs, R, ha, hout, hpos, hm, hk⟩

public abbrev BnBitwiseCallWp (Γ : Env) : Prop :=
  ∀ {rs : List Ty} {Q : Post rs} {X : XPost}
    {op a na b nb out : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    {aXs bXs outXs : List (BitVec 64)} {R : Mem 64 → Prop},
    (op = 0#64 ∨ op = 1#64 ∨ op = 2#64) → na.toNat ≤ aXs.length → nb.toNat ≤ bXs.length →
    ((if op = 0#64 then min na.toNat nb.toNat else max na.toNat nb.toNat) ≤ outXs.length) →
    (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs ⋆ R) m →
    (∀ outXs' m',
      let aVal := limbsVal (aXs.take na.toNat)
      let bVal := limbsVal (bXs.take nb.toNat)
      let res := if op = 0#64 then Nat.land aVal bVal else if op = 1#64 then Nat.lor aVal bVal
        else Nat.xor aVal bVal
      let tn := limbLenNat res
      outXs'.length = outXs.length → tn ≤ outXs.length → limbsVal (outXs'.take tn) = res →
      (array64 a aXs ⋆ array64 b bXs ⋆ array64 out outXs' ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64 tn, ())) m') →
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bn_bitwise"
        (Arg.var op, Arg.var a, Arg.var na, Arg.var b, Arg.var nb, Arg.var out, ()) k) m

public theorem bn_bitwise_call_wp (Γ : Env) (hCallee : Γ.Has "bn_bitwise" bnBitwiseSpec) :
    BnBitwiseCallWp Γ := by
  intro rs Q X op a na b nb out k m aXs bXs outXs R hop ha hb hout hm hk
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hCallee
  exact ⟨aXs, bXs, outXs, R, hop, ha, hb, hout, hm, hk⟩

public abbrev BnShlCallWp (Γ : Env) : Prop :=
  ∀ {rs : List Ty} {Q : Post rs} {X : XPost}
    {a na ws bs out : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    {aXs outXs : List (BitVec 64)} {R : Mem 64 → Prop},
    na.toNat ≤ aXs.length → bs.toNat < 64 →
    (na.toNat = 0 ∨ ws.toNat + na.toNat + 1 ≤ outXs.length) → ws.toNat + na.toNat + 1 < 2 ^ 64 →
    (array64 a aXs ⋆ array64 out outXs ⋆ R) m →
    (∀ outXs' m',
      let res := limbsVal (aXs.take na.toNat) <<< (64 * ws.toNat + bs.toNat)
      let tn := limbLenNat res
      outXs'.length = outXs.length → tn ≤ outXs.length → limbsVal (outXs'.take tn) = res →
      (array64 a aXs ⋆ array64 out outXs' ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64 tn, ())) m') →
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_shl"
        (Arg.var a, Arg.var na, Arg.var ws, Arg.var bs, Arg.var out, ()) k) m

public theorem bn_shl_call_wp (Γ : Env) (hCallee : Γ.Has "bn_shl" bnShlSpec) : BnShlCallWp Γ := by
  intro rs Q X a na ws bs out k m aXs outXs R ha hbs hout hlt hm hk
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hCallee
  exact ⟨aXs, outXs, R, ha, hbs, hout, hlt, hm, hk⟩

public abbrev BnShrCallWp (Γ : Env) : Prop :=
  ∀ {rs : List Ty} {Q : Post rs} {X : XPost}
    {a na ws bs out : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    {aXs outXs : List (BitVec 64)} {R : Mem 64 → Prop},
    na.toNat ≤ aXs.length → bs.toNat < 64 →
    (na.toNat ≤ ws.toNat ∨ na.toNat - ws.toNat ≤ outXs.length) →
    (array64 a aXs ⋆ array64 out outXs ⋆ R) m →
    (∀ outXs' m',
      let res := limbsVal (aXs.take na.toNat) >>> (64 * ws.toNat + bs.toNat)
      let tn := limbLenNat res
      outXs'.length = outXs.length → tn ≤ outXs.length → limbsVal (outXs'.take tn) = res →
      (array64 a aXs ⋆ array64 out outXs' ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64 tn, ())) m') →
    wp Γ Q X
      (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bn_shr"
        (Arg.var a, Arg.var na, Arg.var ws, Arg.var bs, Arg.var out, ()) k) m

public theorem bn_shr_call_wp (Γ : Env) (hCallee : Γ.Has "bn_shr" bnShrSpec) : BnShrCallWp Γ := by
  intro rs Q X a na ws bs out k m aXs outXs R ha hbs hout hm hk
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hCallee
  exact ⟨aXs, outXs, R, ha, hbs, hout, hm, hk⟩

public abbrev BnNatLenRtCallWp (Γ : Env) : Prop :=
  ∀ {rs : List Ty} {Q : Post rs} {X : XPost}
    {rt a scr : BitVec 64} {st : RtC0State} {scrLimbs : List (BitVec 64)}
    {val : Nat} {objs : List LcnfObj} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64},
    natRep a val objs → (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m →
    wp Γ Q X (k (BitVec.ofNat 64 (limbLenNat val), ())) m →
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64]) "bn_nat_len" (Arg.var a, ()) k) m

public theorem bn_nat_len_rt_call_wp (Γ : Env) (hCallee : Γ.Has "bn_nat_len" bnNatLenSpec) :
    BnNatLenRtCallWp Γ := by
  intro rs Q X rt a scr st scrLimbs val objs R k m hrep hm hk
  dsimp only [bigNumRtInv] at hm
  exact bn_nat_len_call_wp Γ hCallee
    (R := rtC0Inv rt st ⋆ cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ array64 scr scrLimbs ⋆ R)
    hrep (by sep_use hm) hk

public abbrev BnRequireScratchRtCallWp (Γ : Env) : Prop :=
  ∀ {rs : List Ty} {Q : Post rs} {X : XPost}
    {rt need scr : BitVec 64} {st : RtC0State} {scrLimbs : List (BitVec 64)}
    {objs : List LcnfObj} {R : Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64},
    BigNumRtWf rt st scr scrLimbs → need.toNat ≤ scrLimbs.length →
    (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m →
    wp Γ Q X (k (scr, ())) m →
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := [i64]) "bn_require_scratch" (Arg.var rt, Arg.var need,
        ()) k) m

public theorem bn_require_scratch_rt_call_wp (Γ : Env)
    (hCallee : Γ.Has "bn_require_scratch" bnRequireScratchSpec) : BnRequireScratchRtCallWp Γ := by
  intro rs Q X rt need scr st scrLimbs objs R k m hwf hneed hm hk
  dsimp only [bigNumRtInv] at hm
  have hcap : (BitVec.ofNat 64 scrLimbs.length).toNat = scrLimbs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwf.2.2.2.2.1]
  exact bn_require_scratch_call_wp Γ hCallee
    (R := rtC0Inv rt st ⋆ array64 scr scrLimbs ⋆ lcnfHeap objs ⋆ R)
    hwf.2.2.1 (by rwa [hcap]) (by sep_use hm) hk

public abbrev IntBnIntLenCallWp (Γ : Env) : Prop :=
  ∀ {Q : Post [i64]} {X : XPost}
    {rt scr a : BitVec 64} {st : RtC0State} {scrLimbs : List (BitVec 64)}
    {val : Int} {objs : List LcnfObj} {R : Mem 64 → Prop} {m : Mem 64},
    intRep a val objs → (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m →
    ∀ {k : Tup Val [i64] → Expr Val Cont [i64]},
    wp Γ Q X (k (BitVec.ofNat 64 (limbLenNat val.natAbs), ())) m →
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "bn_int_len" (Arg.var a, ()) k) m

public theorem int_bn_int_len_call_wp (Γ : Env) (hCallee : Γ.Has "bn_int_len" bnIntLenSpec) :
    IntBnIntLenCallWp Γ := by
  intro Q X rt scr a st scrLimbs val objs R m hrep hm k hk
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hCallee
  dsimp only [bnIntLenSpec, vals, Arg.val]
  exact ⟨val, objs, bigNumRtInv rt st scr scrLimbs ⋆ R, hrep, sep_cast_ac hm (by ac_rfl), hk⟩

public abbrev IntBnRequireScratchCallWp (Γ : Env) : Prop :=
  ∀ {Q : Post [i64]} {X : XPost} {rt need scr : BitVec 64}
    {st : RtC0State} {scrLimbs : List (BitVec 64)} {objs : List LcnfObj}
    {R : Mem 64 → Prop} {m : Mem 64},
    BigNumRtWf rt st scr scrLimbs → need.toNat ≤ scrLimbs.length →
    (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m →
    ∀ {k : Tup Val [i64] → Expr Val Cont [i64]}, wp Γ Q X (k (scr, ())) m →
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "bn_require_scratch"
        (Arg.var rt, Arg.var need, ()) k) m

public theorem int_bn_require_scratch_call_wp (Γ : Env)
    (hCallee : Γ.Has "bn_require_scratch" bnRequireScratchSpec) : IntBnRequireScratchCallWp Γ := by
  intro Q X rt need scr st scrLimbs objs R m hwf hneed hm k hk
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hCallee
  dsimp only [bnRequireScratchSpec, vals, Arg.val]
  dsimp only [bigNumRtInv] at hm
  refine ⟨scr, BitVec.ofNat 64 scrLimbs.length,
    rtC0Inv rt st ⋆ array64 scr scrLimbs ⋆ lcnfHeap objs ⋆ R, hwf.2.2.1, ?_, by sep_use hm, hk⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwf.2.2.2.2.1]; exact hneed

public abbrev IntBnLoadIntCallWp (Γ : Env) : Prop :=
  ∀ {Q : Post [i64]} {X : XPost} {a dst : BitVec 64}
    {val : Int} {objs : List LcnfObj} {xs : List (BitVec 64)}
    (F : Mem 64 → Prop) {m : Mem 64},
    intRep a val objs → xs.length = limbLenNat val.natAbs →
    (lcnfHeap objs ⋆ array64 dst xs ⋆ F) m →
    ∀ {k : Tup Val [i64] → Expr Val Cont [i64]},
    (∀ xs' m', xs'.length = limbLenNat val.natAbs → limbsVal xs' = val.natAbs →
      (lcnfHeap objs ⋆ array64 dst xs' ⋆ F) m' →
      wp Γ Q X (k (((BitVec.ofNat 64 (limbLenNat val.natAbs) <<< 1#64) |||
        (if val < 0 then 1#64 else 0#64)), ())) m') →
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "bn_load_int" (Arg.var a, Arg.var dst, ()) k) m

public theorem int_bn_load_int_call_wp (Γ : Env) (hCallee : Γ.Has "bn_load_int" bnLoadIntSpec) :
    IntBnLoadIntCallWp Γ := by
  intro Q X a dst val objs xs F m hrep hlen hm k hk
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hCallee
  dsimp only [bnLoadIntSpec, vals, Arg.val]
  refine ⟨val, objs, xs, F, hrep, by rw [hlen]; exact Nat.le_refl _, hm,
    fun xs' m' hlen' hval' _ hm' => ?_⟩
  rw [List.take_of_length_le (by rw [hlen', hlen]; exact Nat.le_refl _)] at hval'
  exact hk xs' m' (by rw [hlen', hlen]) hval' hm'

public abbrev IntBnIntFromLimbsCallWp (Γ : Env) : Prop :=
  ∀ {Q : Post [i64]} {X : XPost} {rt negW buf : BitVec 64} {n : Nat}
    {st : RtC0State} {xs : List (BitVec 64)} {objs : List LcnfObj}
    (F : Mem 64 → Prop) {m : Mem 64} {z : Int},
    n < 2 ^ 60 → n ≤ xs.length → n ≤ mpzMaxLimbs → st.Bounded48 → trimLenLoop xs n = n →
    ((if n = 0 then (0 : Int) else if negW = 0#64 then (limbsVal (xs.take n) : Int)
      else -(limbsVal (xs.take n) : Int)) = z) →
    ((z < -(2 ^ 62 : Int) ∨ (2 ^ 62 : Int) ≤ z) → canAllocBytes st (16 + 8 * n)) →
    (rtC0Inv rt st ⋆ array64 buf xs ⋆ lcnfHeap objs ⋆ F) m →
    ∀ {k : Tup Val [i64] → Expr Val Cont [i64]},
    (∀ res st' objs' m', st'.PreservesMeta st → st'.rem ≤ st.rem → st'.Bounded48 →
      intRep res z objs' → (∀ o ∈ objs, o ∈ objs') →
      (rtC0Inv rt st' ⋆ array64 buf xs ⋆ lcnfHeap objs' ⋆ F) m' → wp Γ Q X (k (res, ())) m') →
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bn_int_from_limbs"
      (Arg.var rt, Arg.var negW, Arg.var buf, Arg.var (BitVec.ofNat 64 n), ()) k) m

public theorem int_bn_int_from_limbs_call_wp (Γ : Env)
    (hCallee : Γ.Has "bn_int_from_limbs" bnIntFromLimbsSpec) : IntBnIntFromLimbsCallWp Γ := by
  intro Q X rt negW buf n st xs objs F m z hn_lt hn_le hn_max hb htrim hval halloc hm k hk
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hCallee
  dsimp only [bnIntFromLimbsSpec, vals, Arg.val]
  have hnbv : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hval' : (if trimLenLoop xs (BitVec.ofNat 64 n).toNat = 0 then (0 : Int)
      else if negW = 0#64 then (limbsVal (xs.take (BitVec.ofNat 64 n).toNat) : Int)
      else -(limbsVal (xs.take (BitVec.ofNat 64 n).toNat) : Int)) = z := by
    rw [hnbv, htrim]; exact hval
  refine ⟨st, xs, objs, F, by rw [hnbv]; exact hn_le, by rw [hnbv]; exact hn_max, hb,
    fun hrz => by rw [hnbv, htrim]; exact halloc (by rwa [hval'] at hrz),
    hm, fun res st' objs' m' hpm hrem hb' hrep' hsm hbg hm' => ?_⟩
  rw [hval'] at hrep' hsm hbg
  refine hk res st' objs' m' hpm hrem hb' hrep' (fun _ ho => ?_) hm'
  by_cases hsm_c : -(2 ^ 62 : Int) ≤ z ∧ z < 2 ^ 62
  · rw [hsm hsm_c]; exact ho
  · rcases hbg (by omega) with ⟨_, _, _, rfl⟩; exact List.mem_cons_of_mem _ ho

public abbrev BnMaxJnz (Γ : Env) : Prop :=
  ∀ {na nb : Nat} (_hna : na < 2 ^ 60) (_hnb : nb < 2 ^ 60) (m : Mem 64) (J : Cont [i64]),
    (∀ xs m', xs = (BitVec.ofNat 64 (max na nb), ()) ∧ m' = m → J xs m') →
    ∀ {Q : Post [i64]} {X : XPost},
      wp Γ Q X
        (Expr.let_
          ({ sig := [i64, i64]
             code := OpCode.ugt i64
             args := (Arg.var (BitVec.ofNat 64 na), Arg.var (BitVec.ofNat 64 nb), ()) } :
            Op Val [Ty.bool])
          fun t => Expr.jnz (Arg.var t.1)
            (Expr.jump J (Arg.var (BitVec.ofNat 64 na), ()))
            (Expr.jump J (Arg.var (BitVec.ofNat 64 nb), ()))) m

public theorem bn_max_jnz (Γ : Env) : BnMaxJnz Γ := by
  intro na nb hna hnb m J hJ Q X; c0_hstraight
  by_cases hgt : nb < na
  · have hugt : BitVec.ofNat 64 nb < BitVec.ofNat 64 na := by
      change (BitVec.ofNat 64 nb).toNat < (BitVec.ofNat 64 na).toNat
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hgt
    refine l2c_jnz_true (by simpa [BitVec.ult] using hugt) ?_; rw [wp_jump]
    exact hJ (BitVec.ofNat 64 na, ()) m ⟨by rw [Nat.max_eq_left (by omega)], rfl⟩
  · have hnugt : ¬(BitVec.ofNat 64 nb < BitVec.ofNat 64 na) := by
      change ¬((BitVec.ofNat 64 nb).toNat < (BitVec.ofNat 64 na).toNat)
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hgt
    refine l2c_jnz_false (by simpa [BitVec.ult] using hnugt) ?_; rw [wp_jump]
    exact hJ (BitVec.ofNat 64 nb, ()) m ⟨by rw [Nat.max_eq_right (by omega)], rfl⟩

public abbrev BnNatPowCallWp (Γ : Env) : Prop :=
  ∀ {rs : List Ty} {Q : Post rs} {X : XPost}
    {rt a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    {st : RtC0State} {scr : BitVec 64} {scrLimbs : List (BitVec 64)}
    {objs : List LcnfObj} {aVal bVal : Nat} {R : Mem 64 → Prop},
    BigNumRtWf rt st scr scrLimbs → natRep a aVal objs → natRep b bVal objs →
    natPowOk aVal bVal scrLimbs.length st →
    (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m →
    (∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      natRep res (aVal ^ bVal) objs' → (∀ o ∈ objs, o.addr = a ∨ o.addr = b → o ∈ objs') →
      (∀ o ∈ objs, o.addr ≠ res → o ∈ objs') →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → wp Γ Q X (k (res, ())) m') →
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_nat_pow"
      (Arg.var rt, Arg.var a, Arg.var b, ()) k) m

public theorem bn_nat_pow_call_wp (Γ : Env) (hCallee : Γ.Has "bn_nat_pow" bnNatPowSpec) :
    BnNatPowCallWp Γ := by
  intro rs Q X rt a b k m st scr scrLimbs objs aVal bVal R hwf ha hb hok hm hk
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hCallee
  exact ⟨st, scr, scrLimbs, objs, aVal, bVal, R, hwf, ha, hb, hok, hm, hk⟩

public abbrev BnNatGcdCallWp (Γ : Env) : Prop :=
  ∀ {rs : List Ty} {Q : Post rs} {X : XPost}
    {rt a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    {st : RtC0State} {scr : BitVec 64} {scrLimbs : List (BitVec 64)}
    {objs : List LcnfObj} {aVal bVal : Nat} {R : Mem 64 → Prop},
    BigNumRtWf rt st scr scrLimbs → natRep a aVal objs → natRep b bVal objs →
    natGcdOk aVal bVal scrLimbs.length st →
    (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m →
    (∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      natRep res (Nat.gcd aVal bVal) objs' → (∀ o ∈ objs, o ∈ objs') →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → wp Γ Q X (k (res, ())) m') →
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bn_nat_gcd"
      (Arg.var rt, Arg.var a, Arg.var b, ()) k) m

public theorem bn_nat_gcd_call_wp (Γ : Env) (hCallee : Γ.Has "bn_nat_gcd" bnNatGcdSpec) :
    BnNatGcdCallWp Γ := by
  intro rs Q X rt a b k m st scr scrLimbs objs aVal bVal R hwf ha hb hok hm hk
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hCallee
  exact ⟨st, scr, scrLimbs, objs, aVal, bVal, R, hwf, ha, hb, hok, hm, hk⟩

public abbrev LcnfNatArithCallWp (Γ : Env) : Prop :=
  ∀ {rs : List Ty} {Q : Post rs} {X : XPost}
    {rt op a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    {st : RtC0State} {scr : BitVec 64} {scrLimbs : List (BitVec 64)}
    {objs : List LcnfObj} {aVal bVal : Nat} {R : Mem 64 → Prop},
    BigNumRtWf rt st scr scrLimbs → natRep a aVal objs → (op.toNat = 17 ∨ natRep b bVal objs) →
    natArithOk op.toNat aVal bVal scrLimbs.length st →
    (bigNumRtInv rt st scr scrLimbs ⋆ lcnfHeap objs ⋆ R) m →
    (∀ res st' scrLimbs' objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem → BigNumRtWf rt st' scr scrLimbs' →
      natArithPost op.toNat aVal bVal res objs objs' →
      (bigNumRtInv rt st' scr scrLimbs' ⋆ lcnfHeap objs' ⋆ R) m' → wp Γ Q X (k (res, ())) m') →
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "lcnf_nat_arith"
      (Arg.var rt, Arg.var op, Arg.var a, Arg.var b, ()) k) m

public theorem lcnf_nat_arith_call_wp (Γ : Env)
    (hCallee : Γ.Has "lcnf_nat_arith" lcnfNatArithSpec) : LcnfNatArithCallWp Γ := by
  intro rs Q X rt op a b k m st scr scrLimbs objs aVal bVal R hwf ha hb hok hm hk
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hCallee
  exact ⟨st, scr, scrLimbs, objs, aVal, bVal, R, hwf, ha, hb, hok, hm, hk⟩

public theorem bn_add_one_call_wp (Γ : Env) (hAddOne : Γ.Has "bn_add_one" bnAddOneSpec)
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
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hAddOne
  exact ⟨aXs, outXs, R, ha, hout, hlt, hm, hk⟩

public theorem bn_int_len_call_wp {Γ : Env}
    (hIntLen : Γ.Has "bn_int_len" bnIntLenSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {a : BitVec 64}
    {val : Int} {objs : List LcnfObj} {F : Mem 64 → Prop} {m : Mem 64}
    (hrep : intRep a val objs) (hm : (lcnfHeap objs ⋆ F) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 64 (limbLenNat val.natAbs), ())) m) :
    wp Γ Q X (.call (as := [i64]) (bs := [i64]) "bn_int_len" (Arg.var a, ()) k) m := by
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hIntLen
  exact ⟨val, objs, F, hrep, hm, hk⟩

public theorem bn_require_scratch_wf_call_wp {Γ : Env}
    (hReqScr : Γ.Has "bn_require_scratch" bnRequireScratchSpec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {rt need scr : BitVec 64}
    {st : RtC0State} {scrLimbs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : BigNumRtWf rt st scr scrLimbs) (hneed : need.toNat ≤ scrLimbs.length)
    (hm : (cell64 (rt + 33672#64) scr ⋆
      cell64 (rt + 33680#64) (BitVec.ofNat 64 scrLimbs.length) ⋆ F) m)
    {k : Tup Val [i64] → Expr Val Cont rs} (hk : wp Γ Q X (k (scr, ())) m) :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i64]) "bn_require_scratch"
      (Arg.var rt, Arg.var need, ()) k) m := by
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hReqScr
  refine ⟨scr, BitVec.ofNat 64 scrLimbs.length, F, hwf.2.2.1, ?_, hm, hk⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwf.2.2.2.2.1]
  exact hneed

public theorem bn_load_int_call_wp {Γ : Env}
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
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hLoadInt
  dsimp only [bnLoadIntSpec, vals, Arg.val]
  refine ⟨val, objs, xs, F, hrep, by rw [hlen]; exact Nat.le_refl _, hm, ?_⟩
  intro xs' m' hlen' hval' _ hm'
  have htake : List.take (limbLenNat val.natAbs) xs' = xs' :=
    List.take_of_length_le (by rw [hlen', hlen]; exact Nat.le_refl _)
  rw [htake] at hval'
  exact hk xs' m' (by rw [hlen', hlen]) hval' hm'

public theorem bn_int_from_limbs_call_wp {Γ : Env}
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
  apply wp_call_of (Γ := Γ) (bs := [i64]); apply hIntFromLimbs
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

public theorem intRep_limbLen_le {w : BitVec 64} {z : Int} {objs : List LcnfObj}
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
