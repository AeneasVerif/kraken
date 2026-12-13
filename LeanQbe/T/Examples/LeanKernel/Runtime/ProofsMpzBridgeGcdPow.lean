/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Ops
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# FrameCalc WP Soundness Proofs for `divmod`, `div`, `mod`, & `gcd` (`ProofsMpzBridgeGcdPow.lean`)

Companion module to `ProofsMpzBridge2.lean` certifying the `4` division/GCD `MpzBridge.lean`
functions (`framecalc.check true`, `<= std3`, `0` `sorry`, standalone `lake env lean` checkable):
- `lk_nat_divmod`, `lk_nat_div`, `lk_nat_mod` (reusing `bn_divmod`, `lk_nat_beq`, `lk_nat_ble`,
  `lk_alloc_mpz_limbs`, `lk_finish_mpz_limbs`)
- `lk_nat_gcd` (scalar Euclidean loop + raw-limb Euclidean loop reusing `bn_divmod`, `bn_trim`,
  `bn_copy`, `lk_nat_beq`, `lk_alloc_mpz_limbs`, `lk_finish_mpz_limbs`).
-/

set_option autoImplicit false
set_option Elab.async false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridgeGcdPow

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.C0Grind LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.LeanLCNF.Runtime.Ref LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Arithmetic, Region, & `LkNatMem` Helpers -/

private theorem wp_call_spec {Γ : Env} {fn : String} {as bs rs : List Ty}
    {S : Spec as bs} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hHas : Γ.Has fn S)
    (hPre : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call fn args k) m :=
  wp_call_of_spec args k (hHas _ m _ X hPre)

private theorem and_one_eq_zero_of_not_scalar {o : BitVec 64}
    (h : isTaggedScalar o = false) : (o &&& 1#64) = 0#64 := by
  unfold isTaggedScalar at h; simpa [bne] using h

private theorem lkBox_eq_shl1 (x : BitVec 64) :
    (x <<< (1 : BitVec 64)) ||| (1 : BitVec 64) = lkBox x := by
  unfold lkBox; rw [BitVec.shiftLeft_eq']; rfl

private theorem bv64_shr1_toNat {o : BitVec 64} {n : Nat} (h : (lkUnbox o).toNat = n) :
    (o >>> (1 : BitVec 64)).toNat = n := by
  simpa [lkUnbox, BitVec.ushiftRight_eq'] using h

private theorem sameRegionsGeom_refl (regs : List RegionEntry) : SameRegionsGeom regs regs :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

private theorem sameRegionsGeom_trans {r1 r2 r3 : List RegionEntry}
    (h12 : SameRegionsGeom r1 r2) (h23 : SameRegionsGeom r2 r3) : SameRegionsGeom r1 r3 := by
  refine ⟨h23.1.trans h12.1, fun i hi1 hi3 => ?_⟩
  have hi2 : i < r2.length := h12.1.symm ▸ hi1
  have a := h12.2 i hi1 hi2; have b := h23.2 i hi2 hi3
  exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩

private theorem region_split_array64 {p : BitVec 64} {n cap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hge : n * 8 ≤ cap) (hfit : cap ≤ 2 ^ 64) (hm : (region p cap ⋆ R) m) :
    ∃ xs : List (BitVec 64), xs.length = n ∧
      (array64 p xs ⋆ region (p + BitVec.ofNat 64 (n * 8)) (cap - n * 8) ⋆ R) m := by
  have hsplit : region p cap =
      (region p (8 * n) ⋆ region (p + BitVec.ofNat 64 (n * 8)) (cap - n * 8)) := by
    have h := region_split (a := p) (n1 := 8 * n) (n2 := cap - n * 8) (by omega)
    rw [show 8 * n + (cap - n * 8) = cap by omega, show 8 * n = n * 8 by omega] at h
    simpa only [show n * 8 = 8 * n by omega] using h
  rw [hsplit] at hm
  have hm0 : (region p (8 * n) ⋆
      (region (p + BitVec.ofNat 64 (n * 8)) (cap - n * 8) ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hm1 : ((fun f => ∃ xs : List (BitVec 64), xs.length = n ∧ array64 p xs f) ⋆
      (region (p + BitVec.ofNat 64 (n * 8)) (cap - n * 8) ⋆ R)) m := by
    refine sep_mono (fun f hf => ?_) hm0
    obtain ⟨xs, hlen, hxs⟩ := region_to_array_bits (b := 8) p n (by omega) hf
    exact ⟨xs, hlen, by rwa [← array64_eq_array] at hxs⟩
  rw [sep_ex_l] at hm1; obtain ⟨xs, hm1⟩ := hm1; rw [sep_pure_l] at hm1
  exact ⟨xs, hm1.1, sep_cast hm1.2 (by ac_rfl)⟩

private theorem array64_tail_to_region {p : BitVec 64} {xs : List (BitVec 64)} {cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hge : xs.length * 8 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (array64 p xs ⋆ region (p + BitVec.ofNat 64 (xs.length * 8)) (cap - xs.length * 8) ⋆
      R) m) :
    (region p cap ⋆ R) m := by
  have hm1 : (region p (8 * xs.length) ⋆
      (region (p + BitVec.ofNat 64 (xs.length * 8)) (cap - xs.length * 8) ⋆ R)) m :=
    sep_mono (P := array64 p xs) (P' := region p (8 * xs.length))
      (fun _ hf => array64_to_region_len xs (by omega) hf) (sep_cast hm (by ac_rfl))
  have hmerge : region p cap =
      (region p (8 * xs.length) ⋆
       region (p + BitVec.ofNat 64 (xs.length * 8)) (cap - xs.length * 8)) := by
    have h := region_split (a := p) (n1 := 8 * xs.length) (n2 := cap - xs.length * 8) (by omega)
    rw [show 8 * xs.length + (cap - xs.length * 8) = cap by omega,
      show BitVec.ofNat 64 (8 * xs.length) = BitVec.ofNat 64 (xs.length * 8) by
        rw [Nat.mul_comm]] at h
    exact h
  have hm2 : ((region p (8 * xs.length) ⋆
      region (p + BitVec.ofNat 64 (xs.length * 8)) (cap - xs.length * 8)) ⋆ R) m :=
    sep_cast hm1 (by ac_rfl)
  rwa [← hmerge] at hm2

private theorem array64_shrink_prefix {p : BitVec 64} {xs : List (BitVec 64)} {k cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hle : k ≤ xs.length) (hge : xs.length * 8 ≤ cap)
    (hfit : cap ≤ 2 ^ 64)
    (hm : (array64 p xs ⋆ region (p + BitVec.ofNat 64 (xs.length * 8)) (cap - xs.length * 8) ⋆
      R) m) :
    (array64 p (xs.take k) ⋆ region (p + BitVec.ofNat 64 (k * 8)) (cap - k * 8) ⋆ R) m := by
  have htkLen : (xs.take k).length = k := List.length_take_of_le hle
  have hdpLen : (xs.drop k).length = xs.length - k := List.length_drop
  conv at hm =>
    arg 1; arg 1; rw [← List.take_append_drop k xs, array64_append, htkLen]
  have hm1 : (array64 (p + BitVec.ofNat 64 (8 * k)) (xs.drop k) ⋆
      (region (p + BitVec.ofNat 64 (xs.length * 8)) (cap - xs.length * 8) ⋆
       array64 p (xs.take k) ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hm2 : (region (p + BitVec.ofNat 64 (8 * k)) (8 * (xs.length - k)) ⋆
      (region (p + BitVec.ofNat 64 (xs.length * 8)) (cap - xs.length * 8) ⋆
       array64 p (xs.take k) ⋆ R)) m :=
    sep_mono (P := array64 (p + BitVec.ofNat 64 (8 * k)) (xs.drop k))
      (P' := region (p + BitVec.ofNat 64 (8 * k)) (8 * (xs.length - k)))
      (fun _ hf => by
        have h0 := array64_to_region_len (xs.drop k) (by rw [hdpLen]; omega) hf
        rwa [hdpLen] at h0) hm1
  have haddrEq : p + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 (8 * (xs.length - k)) =
      p + BitVec.ofNat 64 (xs.length * 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      show 8 * k + 8 * (xs.length - k) = xs.length * 8 by omega]
  have hmerge : region (p + BitVec.ofNat 64 (k * 8)) (cap - k * 8) =
      (region (p + BitVec.ofNat 64 (8 * k)) (8 * (xs.length - k)) ⋆
       region (p + BitVec.ofNat 64 (xs.length * 8)) (cap - xs.length * 8)) := by
    have h := region_split (a := p + BitVec.ofNat 64 (8 * k))
      (n1 := 8 * (xs.length - k)) (n2 := cap - xs.length * 8) (by omega)
    rw [show 8 * (xs.length - k) + (cap - xs.length * 8) = cap - k * 8 by omega,
      haddrEq] at h
    simpa only [Nat.mul_comm k 8] using h
  have hm3 : ((region (p + BitVec.ofNat 64 (8 * k)) (8 * (xs.length - k)) ⋆
      region (p + BitVec.ofNat 64 (xs.length * 8)) (cap - xs.length * 8)) ⋆
      (array64 p (xs.take k) ⋆ R)) m := sep_cast hm2 (by ac_rfl)
  rw [← hmerge] at hm3
  exact sep_cast hm3 (by ac_rfl)

private theorem limbLenNat_eq_of_nonzero_last {xs : List (BitVec 64)}
    (hpos : 0 < xs.length) (htop : xs[xs.length - 1]! ≠ 0#64) :
    xs.length = limbLenNat (limbsVal xs) := by
  have hne : xs ≠ [] := List.ne_nil_of_length_pos hpos
  have hlast : xs.getLast hne ≠ 0#64 := by
    rw [List.getLast_eq_getElem]
    simpa [getElem!_pos xs (xs.length - 1) (by omega)] using htop
  have hge1 : 1 ≤ limbsVal xs :=
    Nat.le_trans Nat.one_le_two_pow (limbsVal_ge_pow_of_nonzero_last hne hlast)
  have hlog := limbsVal_log2 hne hlast
  have hclz : (xs.getLast hne).clz.toNat < 64 := by
    rw [BitVec.toNat_clz, ite_eq_right (fun h => hlast (BitVec.eq_of_toNat_eq (by simp [h])))]
    omega
  unfold limbLenNat; rw [ite_eq_right (by omega : ¬ limbsVal xs = 0), hlog]; omega

private theorem limbLenNat_mono_le {a b : Nat} (hle : a ≤ b) : limbLenNat a ≤ limbLenNat b := by
  unfold limbLenNat
  by_cases ha : a = 0
  · simp [ha]
  · have hb : b ≠ 0 := by omega
    simp only [ha, hb, ↓reduceIte]
    have hlt : b < 2 ^ (b.log2 + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
    have hlog : a.log2 < b.log2 + 1 := (Nat.log2_lt ha).mpr (Nat.lt_of_le_of_lt hle hlt)
    omega

private theorem sep_or_l {P1 P2 Q : Mem 64 → Prop} {m : Mem 64} :
    ((fun f => P1 f ∨ P2 f) ⋆ Q) m ↔ (P1 ⋆ Q) m ∨ (P2 ⋆ Q) m := by
  constructor
  · intro h
    rcases sep_iff.mp h with ⟨m1, m2, hm, hd, h1 | h2, hQ⟩
    · exact Or.inl (sep_iff.mpr ⟨m1, m2, hm, hd, h1, hQ⟩)
    · exact Or.inr (sep_iff.mpr ⟨m1, m2, hm, hd, h2, hQ⟩)
  · rintro (h | h)
    · rcases sep_iff.mp h with ⟨m1, m2, hm, hd, h1, hQ⟩
      exact sep_iff.mpr ⟨m1, m2, hm, hd, Or.inl h1, hQ⟩
    · rcases sep_iff.mp h with ⟨m1, m2, hm, hd, h2, hQ⟩
      exact sep_iff.mpr ⟨m1, m2, hm, hd, Or.inr h2, hQ⟩

private theorem lkNatMem_scalar_props {o : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n ≤ lkMaxSmallNat) (hm : (LkNatMem o n ⋆ R) m) :
    o = lkBox (BitVec.ofNat 64 n) ∧ isTaggedScalar o = true ∧
    (lkUnbox o).toNat = n ∧ R m := by
  unfold LkNatMem at hm; simp only [hle, ↓reduceIte] at hm
  rw [sep_pure_l, emp_sep] at hm; obtain ⟨rfl, hR⟩ := hm
  have hsc := isTaggedScalar_lkBox (BitVec.ofNat 64 n)
  have hbv : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]
  have hunbox : (lkUnbox (lkBox (BitVec.ofNat 64 n))).toNat = n := by
    rw [lkBox_unbox_small _ (by rw [hbv]; exact hle), hbv]
  exact ⟨rfl, hsc, hunbox, hR⟩

private theorem lkNatMem_mpz_props {o : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hgt : lkMaxSmallNat < n) (hm : (LkNatMem o n ⋆ R) m) :
    ∃ (e : LkHeapObj) (mpAlloc mpSize : BitVec 32) (mpD : BitVec 64)
      (limbs : List (BitVec 64)) (limbCap : Nat),
      isTaggedScalar o = false ∧
      e.pay = .mpz mpAlloc mpSize mpD limbs limbCap ∧
      e.pay.Wf e.hdr e.cap ∧
      mpD ≠ 0#64 ∧
      mpSize.toNat = limbs.length ∧
      limbs.length < lkMaxMpzLimbs ∧
      0 < limbs.length ∧
      limbs[limbs.length - 1]! ≠ 0#64 ∧
      limbsVal limbs = n ∧
      (e.atPtr o ⋆ R) m := by
  have hnot : ¬ n ≤ lkMaxSmallNat := by omega
  unfold LkNatMem at hm; simp only [hnot, ↓reduceIte] at hm
  rw [sep_ex_l] at hm; obtain ⟨e, hm⟩ := hm
  rw [sep_ex_l] at hm; obtain ⟨mpAlloc, hm⟩ := hm
  rw [sep_ex_l] at hm; obtain ⟨mpSize, hm⟩ := hm
  rw [sep_ex_l] at hm; obtain ⟨mpD, hm⟩ := hm
  rw [sep_ex_l] at hm; obtain ⟨limbs, hm⟩ := hm
  rw [sep_ex_l] at hm; obtain ⟨limbCap, hm⟩ := hm
  repeat rw [sep_pure_l] at hm
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hm
  exact ⟨e, mpAlloc, mpSize, mpD, limbs, limbCap, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

private theorem lkNatMem_of_mpz {o : BitVec 64} {n : Nat} {e : LkHeapObj}
    {mpAlloc mpSize : BitVec 32} {mpD : BitVec 64} {limbs : List (BitVec 64)} {limbCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hgt : lkMaxSmallNat < n) (hsc : isTaggedScalar o = false)
    (hpay : e.pay = .mpz mpAlloc mpSize mpD limbs limbCap) (hwf : e.pay.Wf e.hdr e.cap)
    (hmpD : mpD ≠ 0#64) (hsz : mpSize.toNat = limbs.length) (hlenMax : limbs.length < lkMaxMpzLimbs)
    (hpos : 0 < limbs.length) (htop : limbs[limbs.length - 1]! ≠ 0#64)
    (hval : limbsVal limbs = n) (hm : (e.atPtr o ⋆ R) m) :
    (LkNatMem o n ⋆ R) m := by
  have hnot : ¬ n ≤ lkMaxSmallNat := by omega
  unfold LkNatMem; simp only [hnot, ↓reduceIte]
  exact sep_mono (fun _ hf =>
    ⟨e, mpAlloc, mpSize, mpD, limbs, limbCap, hsc, hpay, hwf, hmpD, hsz, hlenMax, hpos, htop,
      hval, hf⟩) hm

private theorem lkNatMem_eq_one_iff {o : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkNatMem o n ⋆ R) m) : o = 1#64 ↔ n = 0 := by
  by_cases hs : n ≤ lkMaxSmallNat
  · obtain ⟨rfl, _, hu, _⟩ := lkNatMem_scalar_props hs hm
    constructor
    · intro h; rw [h] at hu; simpa [lkUnbox] using hu.symm
    · intro h; subst h; decide
  · obtain ⟨_, _, _, _, _, _, hsc, _⟩ := lkNatMem_mpz_props (by omega) hm
    constructor
    · intro h; rw [h] at hsc; exact absurd hsc (by decide)
    · intro h; omega

private theorem lkNatPairMem_a_props {a b : BitVec 64} {aVal bVal : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (LkNatPairMem a b aVal bVal ⋆ R) m) :
    (a = 1#64 ↔ aVal = 0) ∧ (b = 1#64 ↔ bVal = 0) ∧
    (aVal ≤ lkMaxSmallNat → isTaggedScalar a = true ∧ (lkUnbox a).toNat = aVal) ∧
    (bVal ≤ lkMaxSmallNat → isTaggedScalar b = true ∧ (lkUnbox b).toNat = bVal) ∧
    (lkMaxSmallNat < aVal → isTaggedScalar a = false) ∧
    (lkMaxSmallNat < bVal → isTaggedScalar b = false) := by
  rcases sep_or_l.mp hm with hAl | hDj
  · rw [sep_pure_l, sep_pure_l] at hAl
    obtain ⟨rfl, rfl, hmA⟩ := hAl
    refine ⟨lkNatMem_eq_one_iff hmA, lkNatMem_eq_one_iff hmA,
      fun h => let x := lkNatMem_scalar_props h hmA; ⟨x.2.1, x.2.2.1⟩,
      fun h => let x := lkNatMem_scalar_props h hmA; ⟨x.2.1, x.2.2.1⟩,
      fun h => by obtain ⟨_, _, _, _, _, _, hsc, _⟩ := lkNatMem_mpz_props h hmA; exact hsc,
      fun h => by obtain ⟨_, _, _, _, _, _, hsc, _⟩ := lkNatMem_mpz_props h hmA; exact hsc⟩
  · have hA : (LkNatMem a aVal ⋆ (LkNatMem b bVal ⋆ R)) m := sep_cast hDj (by ac_rfl)
    have hB : (LkNatMem b bVal ⋆ (LkNatMem a aVal ⋆ R)) m := sep_cast hDj (by ac_rfl)
    refine ⟨lkNatMem_eq_one_iff hA, lkNatMem_eq_one_iff hB,
      fun h => let x := lkNatMem_scalar_props h hA; ⟨x.2.1, x.2.2.1⟩,
      fun h => let x := lkNatMem_scalar_props h hB; ⟨x.2.1, x.2.2.1⟩,
      fun h => by obtain ⟨_, _, _, _, _, _, hsc, _⟩ := lkNatMem_mpz_props h hA; exact hsc,
      fun h => by obtain ⟨_, _, _, _, _, _, hsc, _⟩ := lkNatMem_mpz_props h hB; exact hsc⟩

private theorem and_and_one_ne0 {a b : BitVec 64}
    (ha : isTaggedScalar a = true) (hb : isTaggedScalar b = true) :
    ((a &&& b) &&& 1#64) ≠ 0#64 := by
  have ha1 : (a &&& 1#64) = 1#64 := by
    have hne : (a &&& 1#64) ≠ 0#64 := bne_iff_ne.mp ha
    have hlt : (a &&& 1#64).toNat < 2 := by
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]; omega
    apply BitVec.eq_of_toNat_eq
    have h0 : (a &&& 1#64).toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
    change (a &&& 1#64).toNat = 1; omega
  have hb1 : (b &&& 1#64) = 1#64 := by
    have hne : (b &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hb
    have hlt : (b &&& 1#64).toNat < 2 := by
      rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]; omega
    apply BitVec.eq_of_toNat_eq
    have h0 : (b &&& 1#64).toNat ≠ 0 := fun h => hne (BitVec.eq_of_toNat_eq h)
    change (b &&& 1#64).toNat = 1; omega
  have h : ((a &&& b) &&& 1#64) = (a &&& 1#64) &&& (b &&& 1#64) := by
    apply BitVec.eq_of_getLsbD_eq; intro i; simp; cases a.getLsbD i <;> cases b.getLsbD i <;> simp
  rw [h, ha1, hb1]; decide

private theorem and_and_one_eq0_left {a b : BitVec 64} (ha : isTaggedScalar a = false) :
    ((a &&& b) &&& 1#64) = 0#64 := by
  have ha0 : (a &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar ha
  have h : ((a &&& b) &&& 1#64) = (a &&& 1#64) &&& b := by
    apply BitVec.eq_of_getLsbD_eq; intro i; simp; cases a.getLsbD i <;> cases b.getLsbD i <;> simp
  rw [h, ha0]; simp

private theorem and_and_one_eq0_right {a b : BitVec 64} (hb : isTaggedScalar b = false) :
    ((a &&& b) &&& 1#64) = 0#64 := by
  have hb0 : (b &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar hb
  have h : ((a &&& b) &&& 1#64) = a &&& (b &&& 1#64) := by
    apply BitVec.eq_of_getLsbD_eq; intro i; simp [Bool.and_assoc]
  rw [h, hb0]; simp

private theorem lkNatOut_mono {rt : BitVec 64} {regs : List RegionEntry} {live : AllocMap}
    {rm : LkRtMeta} {resVal : Nat} {p : BitVec 64} {F1 F2 : Mem 64 → Prop} {m' : Mem 64}
    (hF : ∀ m0, F1 m0 → F2 m0)
    (ho : LkNatOut rt regs live rm resVal p F1 m') :
    LkNatOut rt regs live rm resVal p F2 m' := by
  unfold LkNatOut at ho ⊢
  by_cases hs : resVal ≤ lkMaxSmallNat
  · simp only [hs, ↓reduceIte] at ho ⊢
    rcases ho with ⟨hp, regs', hg, hm'⟩
    let G := MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm
    exact ⟨hp, regs', hg,
      sep_cast (sep_mono hF (sep_cast hm' (by dsimp only [G]; ac_rfl) : (F1 ⋆ G) m'))
        (by dsimp only [G]; ac_rfl)⟩
  · simp only [hs, ↓reduceIte] at ho ⊢
    rcases ho with ⟨hp, regs', hg, hm'⟩ |
      ⟨regs', lp, limbs, lcap, zcap, hg, hp1, hp2, hp3, hl1, hl2, hl3, hlen, hpos, htop,
        hval, hlc, hzc, hln, hpn, hm'⟩
    · let G := MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm
      exact Or.inl ⟨hp, regs', hg,
        sep_cast (sep_mono hF (sep_cast hm' (by dsimp only [G]; ac_rfl) : (F1 ⋆ G) m'))
          (by dsimp only [G]; ac_rfl)⟩
    · let G := MultiHeapInv rt regs' (AllocMap.insert (AllocMap.insert live lp lcap) p zcap) ⋆
        lkRtMetaMem rt
          { rm with
              liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat
              liveMpzLimbs := (BitVec.ofNat 64 rm.liveMpzLimbs + 1#64).toNat } ⋆
        LkHeapObj.atPtr p
          { hdr := lkMkMpzHdr, cap := zcap
            pay := .mpz (BitVec.ofNat 32 limbs.length)
                     (BitVec.ofNat 32 limbs.length) lp limbs lcap }
      exact Or.inr ⟨regs', lp, limbs, lcap, zcap, hg, hp1, hp2, hp3, hl1, hl2, hl3,
        hlen, hpos, htop, hval, hlc, hzc, hln, hpn,
        sep_cast (sep_mono hF (sep_cast hm' (by dsimp only [G]; ac_rfl) : (F1 ⋆ G) m'))
          (by dsimp only [G]; ac_rfl)⟩

/-! ## 2. Definitionally Equal Callee Spec Aliases & Public Specifications (`4` Functions) -/

public section

/-- Definitionally identical to `ProofsMpzBridge2.LkNatOutOom` (non-colliding `abbrev`). -/
abbrev LkNatOutOomG (rt : BitVec 64) (regs : List RegionEntry) (live : AllocMap)
    (rm : LkRtMeta) (resVal : Nat) (p : BitVec 64) (F : Mem 64 → Prop) (m' : Mem 64) : Prop :=
  (p = 0#64 ∧
   ∃ regs', SameRegionsGeom regs regs' ∧
     (MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆ F) m') ∨
  LkNatOut rt regs live rm resVal p F m'

/-- Definitionally identical to `ProofsMpzBridge2.lkAllocMpzLimbsSpec` (non-colliding `abbrev`). -/
abbrev lkAllocMpzLimbsSpecG : Spec [i64, i64, i64] [i64] :=
  fun (rt, src, nlimbs, ()) m Q _ =>
    if lkMaxMpzLimbs < nlimbs.toNat then
      Q (0#64, ()) m
    else
      ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
        (srcXs : List (BitVec 64)) (R : Mem 64 → Prop),
        nlimbs.toNat ≤ srcXs.length ∧
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ array64 src srcXs ⋆ R) m ∧
        ∀ p m',
          LkNatOut rt regs live rm (limbsVal (srcXs.take nlimbs.toNat)) p
            (array64 src srcXs ⋆ R) m' →
          Q (p, ()) m'

/-- `lk_nat_divmod(rt, a, b, want_mod)`: returns `aVal / bVal` (`want_mod = 0`) or `aVal % bVal`
(`want_mod ≠ 0`), matching Lean `Nat.div` / `Nat.mod` at `bVal = 0`. -/
@[expose] def lkNatDivModSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, a, b, wantMod, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (aVal bVal : Nat) (R : Mem 64 → Prop),
      let resVal := if wantMod = 0#64 then aVal / bVal else aVal % bVal
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R) m ∧
      ∀ p m',
        LkNatOutOomG rt regs live rm resVal p (LkNatPairMem a b aVal bVal ⋆ R) m' →
        Q (p, ()) m'

/-- `lk_nat_div(rt, pool, a, b) -> canonical LkObj(aVal / bVal)`. -/
@[expose] def lkNatDivSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (aVal bVal : Nat) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R) m ∧
      ∀ p m',
        LkNatOutOomG rt regs live rm (aVal / bVal) p (LkNatPairMem a b aVal bVal ⋆ R) m' →
        Q (p, ()) m'

/-- `lk_nat_mod(rt, pool, a, b) -> canonical LkObj(aVal % bVal)`. -/
@[expose] def lkNatModSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (aVal bVal : Nat) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R) m ∧
      ∀ p m',
        LkNatOutOomG rt regs live rm (aVal % bVal) p (LkNatPairMem a b aVal bVal ⋆ R) m' →
        Q (p, ()) m'

/-- `lk_nat_gcd(rt, pool, a, b) -> canonical LkObj(Nat.gcd aVal bVal)`. -/
@[expose] def lkNatGcdSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (aVal bVal : Nat) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R) m ∧
      ∀ p m',
        LkNatOutOomG rt regs live rm (Nat.gcd aVal bVal) p (LkNatPairMem a b aVal bVal ⋆ R) m' →
        Q (p, ()) m'

theorem lkNatDivModSpec_xfree : lkNatDivModSpec.XFree := by xfree
theorem lkNatDivSpec_xfree : lkNatDivSpec.XFree := by xfree
theorem lkNatModSpec_xfree : lkNatModSpec.XFree := by xfree
theorem lkNatGcdSpec_xfree : lkNatGcdSpec.XFree := by xfree

end

/-! ## 3. WP Proofs: `lk_nat_divmod`, `lk_nat_div`, `lk_nat_mod` -/

private theorem lk_alloc_mpz_copy_call_wp {Γ : Env}
    (hAllocLimbs : Γ.Has "lk_alloc_mpz_limbs" lkAllocMpzLimbsSpecG)
    {rt o : BitVec 64} {n : Nat} {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {e : LkHeapObj} {ma ms : BitVec 32} {md : BitVec 64} {ls : List (BitVec 64)} {lc : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hgt : lkMaxSmallNat < n) (hsc : isTaggedScalar o = false)
    (hpay : e.pay = .mpz ma ms md ls lc) (hwf : e.pay.Wf e.hdr e.cap)
    (hmd : md ≠ 0#64) (hsz : ms.toNat = ls.length) (hlenMax : ls.length < lkMaxMpzLimbs)
    (hpos : 0 < ls.length) (htop : ls[ls.length - 1]! ≠ 0#64) (hval : limbsVal ls = n)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ e.atPtr o ⋆ F) m)
    (hQ : ∀ p m', LkNatOut rt regs live rm n p (LkNatMem o n ⋆ F) m' → Q (p, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "lk_alloc_mpz_limbs"
      (Arg.var rt, Arg.var md, Arg.var (ms.setWidth 64), ())
      (fun (p : Tup Val [i64]) => .ret (Arg.var p.1, ()))) m := by
  have hms64 : (ms.setWidth 64).toNat = ls.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := ms.isLt; omega), hsz]
  have hnotGt : ¬ lkMaxMpzLimbs < (ms.setWidth 64).toNat := by rw [hms64]; omega
  unfold LkHeapObj.atPtr at hm; rw [hpay] at hm
  unfold LkObjPayload.atPtr at hm; simp only [hmd, ↓reduceIte] at hm
  refine wp_call_spec hAllocLimbs ?_
  dsimp only [vals, Arg.val, lkAllocMpzLimbsSpecG]
  rw [ite_eq_right hnotGt]
  refine ⟨regs, live, rm, ls,
    LeanObjHdr.bytesRep.atPtr o e.hdr ⋆ cell (t := i32) (o + 8#64) ma ⋆
    cell (t := i32) (o + 12#64) ms ⋆ cell64 (o + 16#64) md ⋆
    region (o + 24#64) (e.cap - 24) ⋆
    region (md + BitVec.ofNat 64 (ls.length * 8)) (lc - ls.length * 8) ⋆ F,
    by rw [hms64]; exact Nat.le_refl _, by framecalc using hm, ?_⟩
  intro p m' hout
  dsimp only [wp]
  rw [hms64, List.take_length, hval] at hout
  refine hQ p m' (lkNatOut_mono (fun m0 h0 => ?_) hout)
  refine lkNatMem_of_mpz hgt hsc hpay hwf hmd hsz hlenMax hpos htop hval ?_
  unfold LkHeapObj.atPtr; rw [hpay]; unfold LkObjPayload.atPtr
  simp only [hmd, ↓reduceIte]; framecalc using h0

private theorem lk_divmod_tail_wp {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    {rt qp rp dbPtr mdA wantMod : BitVec 64} {na nb : BitVec 64}
    {regs regs2 : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {lsA bXs qXs rXs : List (BitVec 64)} {qcap rcap aVal bVal : Nat}
    {Rpair Rrest : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hgeom : SameRegionsGeom regs regs2)
    (hqpNe : qp ≠ 0#64) (hqpMod : qp.toNat % 16 = 0) (hqpNone : live qp = none)
    (hrpNe : rp ≠ 0#64) (hrpMod : rp.toNat % 16 = 0) (hrpNeQp : rp ≠ qp) (hrpNone : live rp = none)
    (hnaPos : 0 < na.toNat) (hnbPos : 0 < nb.toNat)
    (hnaLen : na.toNat = lsA.length) (hnbLen : nb.toNat = bXs.length)
    (hnaMax : lsA.length < lkMaxMpzLimbs) (hnbLeA : nb.toNat ≤ na.toNat)
    (hqLen : qXs.length = na.toNat) (hrLen : rXs.length = nb.toNat)
    (hqcapGe : na.toNat * 8 ≤ qcap) (hqcapLe : qcap ≤ 2 ^ 64)
    (hrcapGe : nb.toNat * 8 ≤ rcap) (hrcapLe : rcap ≤ 2 ^ 64)
    (hbTop : bXs[nb.toNat - 1]! ≠ 0#64)
    (hvalA : limbsVal lsA = aVal) (hvalB : limbsVal bXs = bVal)
    (hm : (array64 mdA lsA ⋆ array64 dbPtr bXs ⋆ array64 qp qXs ⋆ array64 rp rXs ⋆
      region (qp + BitVec.ofNat 64 (na.toNat * 8)) (qcap - na.toNat * 8) ⋆
      MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live qp qcap) rp rcap) ⋆
      lkRtMetaMem rt rm ⋆ Rrest) m)
    (hCloseForQ : ∀ {rXs' : List (BitVec 64)} {G : Mem 64 → Prop} {m' : Mem 64},
      rXs'.length = nb.toNat →
      (array64 mdA lsA ⋆ array64 dbPtr bXs ⋆ array64 rp rXs' ⋆ Rrest ⋆ G) m' →
      (region rp rcap ⋆ Rpair ⋆ G) m')
    (hCloseForR : ∀ {rXs' : List (BitVec 64)} {G : Mem 64 → Prop} {m' : Mem 64},
      rXs'.length = nb.toNat →
      (array64 mdA lsA ⋆ array64 dbPtr bXs ⋆ array64 rp rXs' ⋆ Rrest ⋆ G) m' →
      (array64 rp rXs' ⋆ region (rp + BitVec.ofNat 64 (nb.toNat * 8)) (rcap - nb.toNat * 8) ⋆
        Rpair ⋆ G) m')
    (hQ : ∀ p m',
      LkNatOutOomG rt regs live rm (if wantMod = 0#64 then aVal / bVal else aVal % bVal) p
        Rpair m' → Q (p, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
      (Arg.var mdA, Arg.var na, Arg.var dbPtr, Arg.var nb, Arg.var qp, Arg.var rp, ())
      (fun _ => .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var wantMod, Arg.imm 0#64, ()))
        (fun c => .jnz (Arg.var c.1)
          (.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var rp, ())
            (fun _ => .call (as := [i64, i64, i64]) (bs := [i64]) "lk_finish_mpz_limbs"
              (Arg.var rt, Arg.var qp, Arg.var na, ())
              (fun (p : Tup Val [i64]) => .ret (Arg.var p.1, ()))))
          (.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var qp, ())
            (fun _ => .call (as := [i64, i64, i64]) (bs := [i64]) "lk_finish_mpz_limbs"
              (Arg.var rt, Arg.var rp, Arg.var nb, ())
              (fun (p : Tup Val [i64]) => .ret (Arg.var p.1, ()))))))) m := by
  refine wp_call_spec hDivMod ?_
  dsimp only [vals, Arg.val]
  have htkA : limbsVal (lsA.take na.toNat) = aVal := by rw [hnaLen, List.take_length, hvalA]
  have htkB : limbsVal (bXs.take nb.toNat) = bVal := by rw [hnbLen, List.take_length, hvalB]
  refine ⟨lsA, bXs, qXs, rXs,
    region (qp + BitVec.ofNat 64 (na.toNat * 8)) (qcap - na.toNat * 8) ⋆
    MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live qp qcap) rp rcap) ⋆
    lkRtMetaMem rt rm ⋆ Rrest,
    hnaPos, hnbPos, by rw [hnaLen]; exact Nat.le_refl _, by rw [hnbLen]; exact Nat.le_refl _,
    by rw [hqLen]; exact Nat.le_refl _, by rw [hrLen]; exact Nat.le_refl _, hbTop,
    by framecalc using hm, ?_⟩
  intro qXs' rXs' m1 hqLen' hrLen' hqVal hrVal hm1
  rw [htkA, htkB] at hqVal hrVal
  have hqLen1 : qXs'.length = na.toNat := hqLen'.trans hqLen
  have hrLen1 : rXs'.length = nb.toNat := hrLen'.trans hrLen
  rw [← hqLen1, List.take_length] at hqVal
  rw [← hrLen1, List.take_length] at hrVal
  by_cases hwm : wantMod = 0#64
  · simp only [hwm, ↓reduceIte] at hQ
    have hm1q := hCloseForQ (m' := m1) hrLen1
      (G := array64 qp qXs' ⋆ region (qp + BitVec.ofNat 64 (na.toNat * 8)) (qcap - na.toNat * 8) ⋆
        MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live qp qcap) rp rcap) ⋆
        lkRtMetaMem rt rm) (by framecalc using hm1)
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_call_spec hFree ?_
        dsimp only [vals, Arg.val]
        refine ⟨regs2, AllocMap.insert (AllocMap.insert live qp qcap) rp rcap,
          array64 qp qXs' ⋆ region (qp + BitVec.ofNat 64 (na.toNat * 8)) (qcap - na.toNat * 8) ⋆
          lkRtMetaMem rt rm ⋆ Rpair, ?_⟩
        simp only [hrpNe, ↓reduceIte]
        refine ⟨rcap, AllocMap.insert_self _ rp rcap, by framecalc using hm1q, ?_⟩
        intro regs3 m2 hgeom3 hm2
        have hrpNoneIns : AllocMap.insert live qp qcap rp = none := by
          rw [AllocMap.insert_ne live hrpNeQp]; exact hrpNone
        rw [AllocMap.erase_insert_of_none hrpNoneIns] at hm2
        refine wp_call_spec hFinish ?_
        dsimp only [vals, Arg.val]
        refine ⟨regs, regs3, live, rm, qXs', qcap, aVal / bVal, Rpair,
          sameRegionsGeom_trans hgeom hgeom3, hqpNe, hqpMod, hqpNone, hqLen1.symm,
          by omega, by rw [hqLen1]; exact hqcapGe, hqcapLe, hqVal,
          by rw [hqLen1]; framecalc using hm2, ?_⟩
        intro p m' hout; dsimp only [wp]; exact hQ p m' (Or.inr hout)
  · simp only [hwm, ↓reduceIte] at hQ
    have hm1r := hCloseForR (m' := m1) hrLen1
      (G := array64 qp qXs' ⋆ region (qp + BitVec.ofNat 64 (na.toNat * 8)) (qcap - na.toNat * 8) ⋆
        MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live qp qcap) rp rcap) ⋆
        lkRtMetaMem rt rm) (by framecalc using hm1)
    have hm1qReg : (region qp qcap ⋆
        (array64 rp rXs' ⋆ region (rp + BitVec.ofNat 64 (nb.toNat * 8)) (rcap - nb.toNat * 8) ⋆
         MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live qp qcap) rp rcap) ⋆
         lkRtMetaMem rt rm ⋆ Rpair)) m1 :=
      array64_tail_to_region (by rw [hqLen1]; exact hqcapGe) hqcapLe
        (by rw [hqLen1]; framecalc using hm1r)
    sym =>
      fsteps_nogrp
      ftactic =>
        refine wp_call_spec hFree ?_
        dsimp only [vals, Arg.val]
        refine ⟨regs2, AllocMap.insert (AllocMap.insert live qp qcap) rp rcap,
          array64 rp rXs' ⋆ region (rp + BitVec.ofNat 64 (nb.toNat * 8)) (rcap - nb.toNat * 8) ⋆
          lkRtMetaMem rt rm ⋆ Rpair, ?_⟩
        simp only [hqpNe, ↓reduceIte]
        have hqpLive : AllocMap.insert (AllocMap.insert live qp qcap) rp rcap qp = some qcap := by
          rw [AllocMap.insert_ne _ (Ne.symm hrpNeQp), AllocMap.insert_self]
        refine ⟨qcap, hqpLive, by framecalc using hm1qReg, ?_⟩
        intro regs3 m2 hgeom3 hm2
        have hliveEq : (AllocMap.insert (AllocMap.insert live qp qcap) rp rcap).erase qp =
            AllocMap.insert live rp rcap := by
          funext q
          by_cases hqr : q = rp
          · subst hqr; rw [AllocMap.erase_ne _ hrpNeQp, AllocMap.insert_self, AllocMap.insert_self]
          · by_cases hqq : q = qp
            · subst hqq; rw [AllocMap.erase_self, AllocMap.insert_ne _ (Ne.symm hrpNeQp), hqpNone]
            · rw [AllocMap.erase_ne _ hqq, AllocMap.insert_ne _ hqr, AllocMap.insert_ne _ hqq,
                AllocMap.insert_ne _ hqr]
        rw [hliveEq] at hm2
        refine wp_call_spec hFinish ?_
        dsimp only [vals, Arg.val]
        refine ⟨regs, regs3, live, rm, rXs', rcap, aVal % bVal, Rpair,
          sameRegionsGeom_trans hgeom hgeom3, hrpNe, hrpMod, hrpNone, hrLen1.symm,
          by omega, by rw [hrLen1]; exact hrcapGe, hrcapLe, hrVal,
          by rw [hrLen1]; framecalc using hm2, ?_⟩
        intro p m' hout; dsimp only [wp]; exact hQ p m' (Or.inr hout)

private theorem lk_divmod_b_data {rt a b : BitVec 64} {m : Mem 64}
    {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {aVal bVal : Nat} {R : Mem 64 → Prop}
    {eA : LkHeapObj} {lsA : List (BitVec 64)}
    (hbPos : 0 < bVal) (hgtAB : bVal < aVal)
    (hposA : 0 < lsA.length) (htopA : lsA[lsA.length - 1]! ≠ 0#64) (hvalA : limbsVal lsA = aVal)
    (hmA : (eA.atPtr a ⋆ LkNatMem b bVal ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m) :
    ∃ (nbVal rwVal : Nat),
      0 < nbVal ∧ nbVal ≤ lsA.length ∧ nbVal ≤ rwVal ∧ rwVal ≤ max 2 lsA.length ∧
      (bVal ≤ lkMaxSmallNat → nbVal = 1 ∧ rwVal = 2 ∧ (b &&& 1#64) ≠ 0#64 ∧
        (b >>> (1 : BitVec 64)).toNat = bVal ∧ (b >>> (1 : BitVec 64)) ≠ 0#64) ∧
      (lkMaxSmallNat < bVal → rwVal = nbVal ∧ (b &&& 1#64) = 0#64 ∧
        ∃ (eB : LkHeapObj) (maB msB : BitVec 32) (mdB : BitVec 64) (lsB : List (BitVec 64))
          (lcB : Nat),
          isTaggedScalar b = false ∧ eB.pay = .mpz maB msB mdB lsB lcB ∧ eB.pay.Wf eB.hdr eB.cap ∧
          mdB ≠ 0#64 ∧ msB.toNat = lsB.length ∧ lsB.length = nbVal ∧ lsB.length < lkMaxMpzLimbs ∧
          0 < lsB.length ∧ lsB[lsB.length - 1]! ≠ 0#64 ∧ limbsVal lsB = bVal ∧
          (eB.atPtr b ⋆ eA.atPtr a ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m) := by
  by_cases hb : bVal ≤ lkMaxSmallNat
  · obtain ⟨_, hbSc, hbU, _⟩ := lkNatMem_scalar_props (o := b)
      (R := eA.atPtr a ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) hb
      (sep_cast hmA (by ac_rfl))
    have hshB : (b >>> (1 : BitVec 64)).toNat = bVal := bv64_shr1_toNat hbU
    exact ⟨1, 2, Nat.zero_lt_one, hposA, by omega, Nat.le_max_left _ _,
      fun _ => ⟨rfl, rfl, bne_iff_ne.mp hbSc, hshB,
        fun hz => by rw [hz] at hshB; change 0 = bVal at hshB; omega⟩,
      fun h => by omega⟩
  · obtain ⟨eB, maB, msB, mdB, lsB, lcB, hbSc, hpayB, hwfB, hmdB, hszB, hlenMaxB, hposB, htopB,
      hvalB, hmAB⟩ := lkNatMem_mpz_props (o := b) (n := bVal)
        (R := eA.atPtr a ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) (by omega)
        (sep_cast hmA (by ac_rfl))
    have hnbLeA : lsB.length ≤ lsA.length := by
      have h1 := limbLenNat_eq_of_nonzero_last hposA htopA
      have h2 := limbLenNat_eq_of_nonzero_last hposB htopB
      rw [hvalA] at h1; rw [hvalB] at h2
      have h3 := limbLenNat_mono_le (Nat.le_of_lt hgtAB); omega
    exact ⟨lsB.length, lsB.length, hposB, hnbLeA, Nat.le_refl _,
      Nat.le_trans hnbLeA (Nat.le_max_right _ _), fun h => by omega,
      fun _ => ⟨rfl, and_one_eq_zero_of_not_scalar hbSc, eB, maB, msB, mdB, lsB, lcB,
        hbSc, hpayB, hwfB, hmdB, hszB, rfl, hlenMaxB, hposB, htopB, hvalB,
        sep_cast hmAB (by ac_rfl)⟩⟩

private theorem lk_nat_divmod_slow_wp (Γ : Env)
    (hBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec)
    (hBle : Γ.Has "lk_nat_ble" lkNatBleSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    (rt a b wantMod : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
    (aVal bVal : Nat) (R : Mem 64 → Prop)
    (hbPos : 0 < bVal) (hgtAB : bVal < aVal) (haGt : lkMaxSmallNat < aVal)
    (hbNe1 : b ≠ 1#64) (handEq0 : ((a &&& b) &&& 1#64) = 0#64)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R) m)
    (hQ : ∀ p m',
      LkNatOutOomG rt regs live rm (if wantMod = 0#64 then aVal / bVal else aVal % bVal) p
        (LkNatPairMem a b aVal bVal ⋆ R) m' → Q (p, ()) m')
    (eA : LkHeapObj) (maA msA : BitVec 32) (mdA : BitVec 64) (lsA : List (BitVec 64)) (lcA : Nat)
    (_haSc : isTaggedScalar a = false) (hpayA : eA.pay = .mpz maA msA mdA lsA lcA)
    (_hwfA : eA.pay.Wf eA.hdr eA.cap) (hmdA : mdA ≠ 0#64) (hszA : msA.toNat = lsA.length)
    (hlenMaxA : lsA.length < lkMaxMpzLimbs) (hposA : 0 < lsA.length)
    (htopA : lsA[lsA.length - 1]! ≠ 0#64) (hvalA : limbsVal lsA = aVal)
    (hmA : (eA.atPtr a ⋆ LkNatMem b bVal ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m) :
    Func.wp Γ lk_nat_divmod.body (rt, a, b, wantMod, ()) m Q X := by
  dsimp only [Func.wp, lk_nat_divmod, lk_nat_divmod_body]
  have hneAB : aVal ≠ bVal := by omega
  have hnotLeAB : ¬ aVal ≤ bVal := by omega
  have hna64 : (msA.setWidth 64).toNat = lsA.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msA.isLt; omega), hszA]
  have hnaNe0 : msA.setWidth 64 ≠ 0#64 := fun hz => by
    have := congrArg BitVec.toNat hz; rw [hna64] at this; change lsA.length = 0 at this; omega
  have hnaNotGt : (0x0FFFFFFF#64 : BitVec 64).ult (msA.setWidth 64) = false := by
    unfold BitVec.ult; rw [hna64]; unfold lkMaxMpzLimbs at hlenMaxA
    simp [show ¬ 0x0FFFFFFF < lsA.length by omega]
  have hshlA : (msA.setWidth 64 <<< (3 : BitVec 64)).toNat = lsA.length * 8 := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hna64,
      show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
      show (2 : Nat) ^ 3 = 8 from rfl,
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
  obtain ⟨nbVal, rwVal, hnbPos, hnbLeA, hnbLeRw, hrwLeMax, hnbSc, hnbMpz⟩ :=
    lk_divmod_b_data hbPos hgtAB hposA htopA hvalA hmA
  have hnbTo : (BitVec.ofNat 64 nbVal).toNat = nbVal := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
  have hrwTo : (BitVec.ofNat 64 rwVal).toNat = rwVal := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
  have hnbNe0 : BitVec.ofNat 64 nbVal ≠ 0#64 := fun hz => by
    have := congrArg BitVec.toNat hz; rw [hnbTo] at this; change nbVal = 0 at this; omega
  have hnbNotGt : (msA.setWidth 64).ult (BitVec.ofNat 64 nbVal) = false := by
    unfold BitVec.ult; rw [hna64, hnbTo]; simp [show ¬ lsA.length < nbVal by omega]
  have hshlRw : (BitVec.ofNat 64 rwVal <<< (3 : BitVec 64)).toNat = rwVal * 8 := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hrwTo,
      show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl,
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
  have hmA_open : (LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆ cell (t := i32) (a + 8#64) maA ⋆
      cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆
      region (a + 24#64) (eA.cap - 24) ⋆ array64 mdA lsA ⋆
      region (mdA + BitVec.ofNat 64 (lsA.length * 8)) (lcA - lsA.length * 8) ⋆
      LkNatMem b bVal ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m := by
    unfold LkHeapObj.atPtr at hmA; rw [hpayA] at hmA
    unfold LkObjPayload.atPtr at hmA; simp only [hmdA, ↓reduceIte] at hmA; framecalc using hmA
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_spec hBeq ?_
      dsimp only [vals, Arg.val]
      refine ⟨aVal, bVal, MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R,
        by framecalc using hm, ?_⟩
      simp only [hneAB, ↓reduceIte]
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_call_spec hBle ?_
          dsimp only [vals, Arg.val]
          refine ⟨aVal, bVal, MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R,
            by framecalc using hm, ?_⟩
          simp only [hnotLeAB, ↓reduceIte]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (fun p m0 => p.1 = BitVec.ofNat 64 nbVal ∧ m0 = m)
                (fun _ ⟨nb0, ⟨⟩⟩ m0 ⟨hnb0, hm0⟩ => ?_)
                (fun Js hJs => by
                  by_cases hb : bVal ≤ lkMaxSmallNat
                  · obtain ⟨hnb1, _, hbOdd, _, _⟩ := hnbSc hb
                    sym => fsteps; tactic => exact ⟨by simp [hnb1], rfl⟩
                  · obtain ⟨_, hbEv, eB, maB, msB, mdB, lsB, lcB, _, hpayB, _, hmdB, hszB, hlenB,
                      _, _, _, _, hmEB⟩ := hnbMpz (by omega)
                    have hmsEq : msB.setWidth 64 = BitVec.ofNat 64 nbVal :=
                      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth,
                        Nat.mod_eq_of_lt (by have := msB.isLt; omega), hszB, hlenB, hnbTo])
                    unfold LkHeapObj.atPtr at hmEB; rw [hpayB] at hmEB
                    unfold LkObjPayload.atPtr at hmEB; simp only [hmdB, ↓reduceIte] at hmEB
                    sym => fsteps; tactic => exact ⟨hmsEq, rfl⟩)
              dsimp only at hnb0; subst nb0; subst m0
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_call_spec hMalloc ?_
                  dsimp only [vals, Arg.val]
                  refine ⟨regs, live, lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R,
                    by framecalc using hm, ?_⟩
                  rintro qp m1 (⟨rfl, _, hm1⟩ |
                    ⟨regs1, qcap, hgeom1, hqpNe, hqpMod, hqcapGe, _, _, _, hqcapFit, hqpNone, hm1⟩)
                  · sym =>
                      fsteps
                      ftactic =>
                        exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs,
                          sep_cast hm1 (by ac_rfl)⟩
                  · change (msA.setWidth 64 <<< (3 : BitVec 64)).toNat ≤ qcap at hqcapGe
                    rw [hshlA] at hqcapGe
                    have hqcapLe : qcap ≤ 2 ^ 64 := by omega
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group (fun p m0 => p.1 = BitVec.ofNat 64 rwVal ∧ m0 = m1)
                          (fun _ ⟨rw0, ⟨⟩⟩ m0 ⟨hrw0, hm0⟩ => ?_)
                          (fun Jr hJr => by
                            by_cases hb : bVal ≤ lkMaxSmallNat
                            · obtain ⟨_, hrw2, hbOdd, _, _⟩ := hnbSc hb
                              sym => fsteps; tactic => exact ⟨by simp [hrw2], rfl⟩
                            · obtain ⟨hrwEq, hbEv, _⟩ := hnbMpz (by omega)
                              sym => fsteps; tactic => exact ⟨by simp [hrwEq], rfl⟩)
                        dsimp only at hrw0; subst rw0; subst m0
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_call_spec hMalloc ?_
                            dsimp only [vals, Arg.val]
                            refine ⟨regs1, AllocMap.insert live qp qcap,
                              region qp qcap ⋆ lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R,
                              by framecalc using hm1, ?_⟩
                            rintro rp m2 (⟨rfl, _, hm2⟩ |
                              ⟨regs2, rcap, hgeom2, hrpNe, hrpMod, hrcapGe, _, _, _, hrcapFit,
                                hrpNone, hm2⟩)
                            · sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_call_spec hFree ?_
                                  dsimp only [vals, Arg.val]
                                  refine ⟨regs1, AllocMap.insert live qp qcap,
                                    lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R, ?_⟩
                                  simp only [hqpNe, ↓reduceIte]
                                  refine ⟨qcap, AllocMap.insert_self live qp qcap,
                                    by framecalc using hm2, ?_⟩
                                  intro regs3 m3 hgeom3 hm3
                                  dsimp only [wp]
                                  rw [AllocMap.erase_insert_of_none hqpNone] at hm3
                                  exact hQ 0#64 m3 (Or.inl ⟨rfl, regs3,
                                    sameRegionsGeom_trans hgeom1 hgeom3, sep_cast hm3 (by ac_rfl)⟩)
                            · have hrpNeQp : rp ≠ qp := fun heq => by
                                subst heq; rw [AllocMap.insert_self] at hrpNone; nomatch hrpNone
                              have hrpNoneLive : live rp = none := by
                                rwa [AllocMap.insert_ne live hrpNeQp] at hrpNone
                              change (BitVec.ofNat 64 rwVal <<< (3 : BitVec 64)).toNat ≤ rcap
                                at hrcapGe
                              rw [hshlRw] at hrcapGe
                              have hrcapLe : rcap ≤ 2 ^ 64 := by omega
                              obtain ⟨qXs, hqLen, hm2a⟩ :=
                                region_split_array64 (p := qp) (n := lsA.length) (cap := qcap)
                                  (R := region rp rcap ⋆
                                    MultiHeapInv rt regs2
                                      (AllocMap.insert (AllocMap.insert live qp qcap) rp rcap) ⋆
                                    lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R)
                                  hqcapGe hqcapLe (sep_cast hm2 (by ac_rfl))
                              obtain ⟨rXs0, hrLen0, hm2b⟩ :=
                                region_split_array64 (p := rp) (n := rwVal) (cap := rcap)
                                  (R := array64 qp qXs ⋆
                                    region (qp + BitVec.ofNat 64 (lsA.length * 8))
                                      (qcap - lsA.length * 8) ⋆
                                    MultiHeapInv rt regs2
                                      (AllocMap.insert (AllocMap.insert live qp qcap) rp rcap) ⋆
                                    lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R)
                                  hrcapGe hrcapLe (sep_cast hm2a (by ac_rfl))
                              clear hm2 hm2a hm1 hmA_open hmA
                              let R2 : Mem 64 → Prop :=
                                array64 rp rXs0 ⋆
                                region (rp + BitVec.ofNat 64 (rwVal * 8)) (rcap - rwVal * 8) ⋆
                                array64 qp qXs ⋆
                                region (qp + BitVec.ofNat 64 (lsA.length * 8))
                                  (qcap - lsA.length * 8) ⋆
                                MultiHeapInv rt regs2
                                  (AllocMap.insert (AllocMap.insert live qp qcap) rp rcap) ⋆
                                lkRtMetaMem rt rm ⋆ R
                              have hm2d : (LkNatMem a aVal ⋆ (LkNatMem b bVal ⋆ R2)) m2 := by
                                rcases sep_or_l.mp (sep_cast hm2b (by dsimp only [R2]; ac_rfl) :
                                    (LkNatPairMem a b aVal bVal ⋆ R2) m2) with hAl | hDj
                                · rw [sep_pure_l, sep_pure_l] at hAl; omega
                                · exact sep_cast hDj (by ac_rfl)
                              obtain ⟨eA2, maA2, msA2, mdA2, lsA2, lcA2, haSc2, hpayA2, hwfA2,
                                hmdA2, hszA2, hlenMaxA2, hposA2, htopA2, hvalA2, hmA2⟩ :=
                                lkNatMem_mpz_props haGt hm2d
                              dsimp only [R2] at hmA2
                              have hlenA2 : lsA2.length = lsA.length := by
                                have h1 := limbLenNat_eq_of_nonzero_last hposA2 htopA2
                                have h2 := limbLenNat_eq_of_nonzero_last hposA htopA
                                rw [hvalA2] at h1; rw [hvalA] at h2; omega
                              let Ra2 : Mem 64 → Prop :=
                                LeanObjHdr.bytesRep.atPtr a eA2.hdr ⋆
                                cell (t := i32) (a + 8#64) maA2 ⋆
                                cell (t := i32) (a + 12#64) msA2 ⋆
                                cell64 (a + 16#64) mdA2 ⋆ region (a + 24#64) (eA2.cap - 24) ⋆
                                region (mdA2 + BitVec.ofNat 64 (lsA2.length * 8))
                                  (lcA2 - lsA2.length * 8)
                              have hcloseA2 : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
                                  (Ra2 ⋆ array64 mdA2 lsA2 ⋆ LkNatMem b bVal ⋆ G) m' →
                                  (LkNatPairMem a b aVal bVal ⋆ G) m' := by
                                intro G m' hm'
                                have hE : (eA2.atPtr a ⋆ (LkNatMem b bVal ⋆ G)) m' := by
                                  unfold LkHeapObj.atPtr; rw [hpayA2]; unfold LkObjPayload.atPtr
                                  simp only [hmdA2, ↓reduceIte]; dsimp only [Ra2] at hm'
                                  framecalc using hm'
                                exact sep_mono (P := LkNatMem a aVal ⋆ LkNatMem b bVal)
                                  (fun _ h => Or.inr h)
                                  (sep_cast (lkNatMem_of_mpz (R := LkNatMem b bVal ⋆ G) haGt haSc2
                                    hpayA2 hwfA2 hmdA2 hszA2 hlenMaxA2 hposA2 htopA2 hvalA2 hE)
                                    (by ac_rfl))
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_join_group
                                    (fun p m3 => ∃ (bXs rXs : List (BitVec 64))
                                        (Rrest : Mem 64 → Prop),
                                      bXs.length = nbVal ∧ rXs.length = nbVal ∧
                                      bXs[nbVal - 1]! ≠ 0#64 ∧ limbsVal bXs = bVal ∧
                                      (array64 mdA2 lsA2 ⋆ array64 p.1 bXs ⋆ array64 qp qXs ⋆
                                       array64 rp rXs ⋆
                                       region (qp + BitVec.ofNat 64 (lsA.length * 8))
                                         (qcap - lsA.length * 8) ⋆
                                       MultiHeapInv rt regs2
                                         (AllocMap.insert (AllocMap.insert live qp qcap) rp rcap) ⋆
                                       lkRtMetaMem rt rm ⋆ Rrest) m3 ∧
                                      (∀ {rXs' : List (BitVec 64)} {G : Mem 64 → Prop}
                                          {m' : Mem 64},
                                        rXs'.length = nbVal →
                                        (array64 mdA2 lsA2 ⋆ array64 p.1 bXs ⋆ array64 rp rXs' ⋆
                                         Rrest ⋆ G) m' →
                                        (region rp rcap ⋆
                                         (LkNatPairMem a b aVal bVal ⋆ R) ⋆ G) m') ∧
                                      (∀ {rXs' : List (BitVec 64)} {G : Mem 64 → Prop}
                                          {m' : Mem 64},
                                        rXs'.length = nbVal →
                                        (array64 mdA2 lsA2 ⋆ array64 p.1 bXs ⋆ array64 rp rXs' ⋆
                                         Rrest ⋆ G) m' →
                                        (array64 rp rXs' ⋆
                                         region (rp + BitVec.ofNat 64 (nbVal * 8))
                                           (rcap - nbVal * 8) ⋆
                                         (LkNatPairMem a b aVal bVal ⋆ R) ⋆ G) m') ∧
                                      (∀ m', (array64 mdA2 lsA2 ⋆ array64 p.1 bXs ⋆ array64 qp qXs ⋆
                                         array64 rp rXs ⋆
                                         region (qp + BitVec.ofNat 64 (lsA.length * 8))
                                           (qcap - lsA.length * 8) ⋆
                                         MultiHeapInv rt regs2
                                           (AllocMap.insert (AllocMap.insert live qp qcap)
                                             rp rcap) ⋆
                                         lkRtMetaMem rt rm ⋆ Rrest) m' →
                                        loadVal m' i64 (a + 16#64) = some mdA2))
                                    (fun _ ⟨db0, ⟨⟩⟩ m3 ⟨bXs, rXs, Rrest, hbL, hrL, hbTop, hvalB,
                                      hm3, hCQ, hCR, hldMdA⟩ => ?_)
                                    (fun Jd hJd => ?_)
                                  · dsimp only at hm3 hCQ hCR hldMdA
                                    have hld : loadVal m3 i64 (a + 16#64) = some mdA2 :=
                                      hldMdA m3 hm3
                                    refine FC.Head.head_wp_add rfl rfl ⟨mdA2, hld, ?_⟩
                                    exact lk_divmod_tail_wp hFree hDivMod hFinish
                                      (lsA := lsA2) (bXs := bXs) (qXs := qXs) (rXs := rXs)
                                      (sameRegionsGeom_trans hgeom1 hgeom2)
                                      hqpNe hqpMod hqpNone hrpNe hrpMod hrpNeQp hrpNoneLive
                                      (by rw [hna64]; exact hposA) (by rw [hnbTo]; exact hnbPos)
                                      (by rw [hna64, hlenA2]) (by rw [hnbTo, hbL])
                                      hlenMaxA2 (by rw [hna64, hnbTo]; exact hnbLeA)
                                      (by rw [hna64]; exact hqLen) (by rw [hnbTo]; exact hrL)
                                      (by rw [hna64]; exact hqcapGe) hqcapLe
                                      (by rw [hnbTo]; omega) hrcapLe
                                      (by rw [hnbTo]; exact hbTop) hvalA2 hvalB
                                      (by rw [hna64]; framecalc using hm3)
                                      (fun hrL' hm' => hCQ (by rwa [hnbTo] at hrL') hm')
                                      (fun hrL' hm' => by
                                        rw [hnbTo]; exact hCR (by rwa [hnbTo] at hrL') hm')
                                      hQ
                                  · by_cases hb : bVal ≤ lkMaxSmallNat
                                    · obtain ⟨hnb1, hrw2, hbOdd, hshB, hubNe0⟩ := hnbSc hb
                                      rw [hrw2] at hrLen0 hrcapGe
                                      rcases rXs0 with _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩ <;> simp at hrLen0
                                      unfold LkHeapObj.atPtr at hmA2; rw [hpayA2] at hmA2
                                      unfold LkObjPayload.atPtr at hmA2
                                      simp only [hmdA2, ↓reduceIte] at hmA2
                                      rw [array64_cons, array64_cons, array64_nil, sep_emp] at hmA2
                                      let ub := b >>> (1 : BitVec 64)
                                      have hmergeSc : ∀ {rXs' : List (BitVec 64)}
                                          {G : Mem 64 → Prop} {m' : Mem 64},
                                          rXs'.length = nbVal →
                                          (array64 mdA2 lsA2 ⋆ array64 (rp + 8#64) [ub] ⋆
                                           array64 rp rXs' ⋆
                                           (region (rp + 16#64) (rcap - 16) ⋆ LkNatMem b bVal ⋆
                                            Ra2 ⋆ R) ⋆ G) m' →
                                          (array64 rp (rXs' ++ [ub]) ⋆
                                           region (rp + BitVec.ofNat 64 ((rXs' ++ [ub]).length * 8))
                                             (rcap - (rXs' ++ [ub]).length * 8) ⋆
                                           (LkNatPairMem a b aVal bVal ⋆ R ⋆ G)) m' := by
                                        intro rXs' G m' hrL' hm'
                                        have hr1 : rXs'.length = 1 := by omega
                                        have h1 := hcloseA2 (m' := m')
                                          (G := R ⋆ array64 rp rXs' ⋆ array64 (rp + 8#64) [ub] ⋆
                                            region (rp + 16#64) (rcap - 16) ⋆ G)
                                          (by framecalc using hm')
                                        rw [array64_append, hr1, List.length_append,
                                          List.length_singleton, hr1]; framecalc using h1
                                      sym =>
                                        fsteps
                                        ftactic =>
                                          rename_i m3 hm3
                                          refine ⟨[ub], [r0],
                                            region (rp + 16#64) (rcap - 16) ⋆ LkNatMem b bVal ⋆
                                            Ra2 ⋆ R,
                                            by simp [hnb1], by simp [hnb1],
                                            by rw [hnb1]; simpa [ub] using hubNe0,
                                            by rw [limbsVal_singleton]; exact hshB, ?_, ?_, ?_, ?_⟩
                                          · simp only [array64_cons, array64_nil, sep_emp]
                                            rw [hrw2] at hm3
                                            have hubEq : (b >>> (1 : BitVec 64)) = b >>> 1 := rfl
                                            dsimp only [ub, Ra2]; rw [hubEq]; framecalc using hm3
                                          · intro rXs' G m' hrL' hm'
                                            have hreg := array64_tail_to_region
                                              (by rw [List.length_append, List.length_singleton,
                                                    hrL', hnb1]; omega)
                                              hrcapLe (hmergeSc hrL' hm')
                                            framecalc using hreg
                                          · intro rXs' G m' hrL' hm'
                                            have hr1 : rXs'.length = 1 := by omega
                                            have hshr := array64_shrink_prefix (k := 1)
                                              (by simp [hr1])
                                              (by rw [List.length_append, List.length_singleton,
                                                    hr1]; omega)
                                              hrcapLe (hmergeSc hrL' hm')
                                            have htk : (rXs' ++ [ub]).take 1 = rXs' := by
                                              rw [List.take_append_of_le_length (by omega),
                                                show (1 : Nat) = rXs'.length from hr1.symm,
                                                List.take_length]
                                            rw [htk] at hshr; rw [hnb1]; framecalc using hshr
                                          · intro m' hm'
                                            dsimp only [Ra2] at hm'
                                            exact loadVal_cell64 (a := a + 16#64) (v := mdA2)
                                              (m := m') (by framecalc using hm')
                                    · obtain ⟨hrwEq, hbEv, _⟩ := hnbMpz (by omega)
                                      obtain ⟨eB2, maB2, msB2, mdB2, lsB2, lcB2, hbSc2, hpayB2,
                                        hwfB2, hmdB2, hszB2, hlenMaxB2, hposB2, htopB2, hvalB2,
                                        hmAB2⟩ := lkNatMem_mpz_props (o := b) (n := bVal)
                                          (R := eA2.atPtr a ⋆ array64 rp rXs0 ⋆
                                            region (rp + BitVec.ofNat 64 (rwVal * 8))
                                              (rcap - rwVal * 8) ⋆
                                            array64 qp qXs ⋆
                                            region (qp + BitVec.ofNat 64 (lsA.length * 8))
                                              (qcap - lsA.length * 8) ⋆
                                            MultiHeapInv rt regs2
                                              (AllocMap.insert (AllocMap.insert live qp qcap)
                                                rp rcap) ⋆
                                            lkRtMetaMem rt rm ⋆ R) (by omega)
                                            (sep_cast hmA2 (by ac_rfl))
                                      have hlenB2 : lsB2.length = nbVal := by
                                        obtain ⟨_, _, _, _, _, _, lsB', _, _, _, _, _, _, hlenB', _,
                                          _, htopB', hvalB', _⟩ := hnbMpz (by omega)
                                        have h1 := limbLenNat_eq_of_nonzero_last hposB2 htopB2
                                        have h2 := limbLenNat_eq_of_nonzero_last
                                          (by omega : 0 < lsB'.length) htopB'
                                        rw [hvalB2] at h1; rw [hvalB'] at h2; omega
                                      let Rb2 : Mem 64 → Prop :=
                                        LeanObjHdr.bytesRep.atPtr b eB2.hdr ⋆
                                        cell (t := i32) (b + 8#64) maB2 ⋆
                                        cell (t := i32) (b + 12#64) msB2 ⋆
                                        cell64 (b + 16#64) mdB2 ⋆
                                        region (b + 24#64) (eB2.cap - 24) ⋆
                                        region (mdB2 + BitVec.ofNat 64 (lsB2.length * 8))
                                          (lcB2 - lsB2.length * 8)
                                      have hcloseBoth : ∀ {rXs' : List (BitVec 64)}
                                          {G : Mem 64 → Prop} {m' : Mem 64},
                                          (array64 mdA2 lsA2 ⋆ array64 mdB2 lsB2 ⋆ array64 rp rXs' ⋆
                                           (region (rp + BitVec.ofNat 64 (rwVal * 8))
                                             (rcap - rwVal * 8) ⋆
                                            Ra2 ⋆ Rb2 ⋆ R) ⋆ G) m' →
                                          (LkNatPairMem a b aVal bVal ⋆
                                           (R ⋆ array64 rp rXs' ⋆
                                            region (rp + BitVec.ofNat 64 (rwVal * 8))
                                              (rcap - rwVal * 8) ⋆ G)) m' := by
                                        intro rXs' G m' hm'
                                        have hEB : (eB2.atPtr b ⋆
                                            (Ra2 ⋆ array64 mdA2 lsA2 ⋆ R ⋆ array64 rp rXs' ⋆
                                             region (rp + BitVec.ofNat 64 (rwVal * 8))
                                               (rcap - rwVal * 8) ⋆ G)) m' := by
                                          unfold LkHeapObj.atPtr; rw [hpayB2]
                                          unfold LkObjPayload.atPtr; simp only [hmdB2, ↓reduceIte]
                                          dsimp only [Rb2] at hm'; framecalc using hm'
                                        have hB1 := lkNatMem_of_mpz (by omega) hbSc2 hpayB2
                                          hwfB2 hmdB2 hszB2 hlenMaxB2 hposB2 htopB2 hvalB2 hEB
                                        exact hcloseA2 (m' := m')
                                          (G := R ⋆ array64 rp rXs' ⋆
                                            region (rp + BitVec.ofNat 64 (rwVal * 8))
                                              (rcap - rwVal * 8) ⋆ G) (by framecalc using hB1)
                                      unfold LkHeapObj.atPtr at hmAB2; rw [hpayA2, hpayB2] at hmAB2
                                      unfold LkObjPayload.atPtr at hmAB2
                                      simp only [hmdA2, hmdB2, ↓reduceIte] at hmAB2
                                      sym =>
                                        fsteps
                                        ftactic =>
                                          refine ⟨lsB2, rXs0,
                                            region (rp + BitVec.ofNat 64 (rwVal * 8))
                                              (rcap - rwVal * 8) ⋆ Ra2 ⋆ Rb2 ⋆ R,
                                            hlenB2, by omega, by rw [← hlenB2]; exact htopB2,
                                            hvalB2,
                                            by dsimp only [Ra2, Rb2]; framecalc using hmAB2,
                                            ?_, ?_, ?_⟩
                                          · intro rXs' G m' hrL' hm'
                                            have hP1 := hcloseBoth hm'
                                            have hreg := array64_tail_to_region
                                              (by rw [hrL', ← hrwEq]; exact hrcapGe) hrcapLe
                                              (by rw [hrL', ← hrwEq]; framecalc using hP1 :
                                                (array64 rp rXs' ⋆
                                                 region (rp + BitVec.ofNat 64 (rXs'.length * 8))
                                                   (rcap - rXs'.length * 8) ⋆
                                                 (LkNatPairMem a b aVal bVal ⋆ R ⋆ G)) m')
                                            framecalc using hreg
                                          · intro rXs' G m' _ hm'
                                            have hP1 := hcloseBoth hm'
                                            rw [hrwEq] at hP1; framecalc using hP1
                                          · intro m' hm'
                                            dsimp only [Ra2] at hm'
                                            exact loadVal_cell64 (a := a + 16#64) (v := mdA2)
                                              (m := m') (by framecalc using hm')

public section

theorem lk_nat_divmod_wp (Γ : Env)
    (hAllocLimbs : Γ.Has "lk_alloc_mpz_limbs" lkAllocMpzLimbsSpecG)
    (hBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec)
    (hBle : Γ.Has "lk_nat_ble" lkNatBleSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec) :
    ∀ xs m Q X, lkNatDivModSpec xs m Q X → Func.wp Γ lk_nat_divmod.body xs m Q X := by
  rintro ⟨rt, a, b, wantMod, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, bVal, R, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_divmod, lk_nat_divmod_body]
  obtain ⟨ha1, hb1, haScP, hbScP, haMpzP, hbMpzP⟩ :=
    lkNatPairMem_a_props (sep_cast hm (by ac_rfl) :
      (LkNatPairMem a b aVal bVal ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
  by_cases hb0 : bVal = 0
  · have hbEq1 : b = 1#64 := hb1.mpr hb0
    by_cases hwm : wantMod = 0#64
    · have hres0 : (if wantMod = 0#64 then aVal / bVal else aVal % bVal) = 0 := by
        simp [hwm, hb0]
      sym =>
        fsteps
        ftactic =>
          refine Or.inr ?_
          unfold LkNatOut
          simp only [hres0, show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; omega, ↓reduceIte]
          exact ⟨by decide, regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
    · have hresA : (if wantMod = 0#64 then aVal / bVal else aVal % bVal) = aVal := by
        simp [hwm, hb0]
      by_cases ha : aVal ≤ lkMaxSmallNat
      · have ⟨haSc, _⟩ := haScP ha
        have haOdd : (a &&& 1#64) ≠ 0#64 := bne_iff_ne.mp haSc
        have haEq : a = lkBox (BitVec.ofNat 64 aVal) := by
          rcases sep_or_l.mp (sep_cast hm (by ac_rfl) :
              (LkNatPairMem a b aVal bVal ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
            with hAl | hDj
          · rw [sep_pure_l, sep_pure_l] at hAl; exact (lkNatMem_scalar_props ha hAl.2.2).1
          · exact (lkNatMem_scalar_props (R := LkNatMem b bVal ⋆ MultiHeapInv rt regs live ⋆
              lkRtMetaMem rt rm ⋆ R) ha (sep_cast hDj (by ac_rfl))).1
        sym =>
          fsteps
          ftactic =>
            refine Or.inr ?_
            unfold LkNatOut; simp only [hresA, ha, ↓reduceIte]
            exact ⟨haEq, regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
      · have haGt : lkMaxSmallNat < aVal := by omega
        have hDisj : ((LkNatMem a aVal ⋆ LkNatMem b bVal) ⋆
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m := by
          rcases sep_or_l.mp (sep_cast hm (by ac_rfl) :
              (LkNatPairMem a b aVal bVal ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
            with hAl | hDj
          · rw [sep_pure_l, sep_pure_l] at hAl; omega
          · exact hDj
        obtain ⟨eA, maA, msA, mdA, lsA, lcA, haSc, hpayA, hwfA, hmdA, hszA, hlenMaxA, hposA, htopA,
          hvalA, hmA⟩ := lkNatMem_mpz_props haGt (sep_cast hDisj (by ac_rfl) :
            (LkNatMem a aVal ⋆ (LkNatMem b bVal ⋆ MultiHeapInv rt regs live ⋆
              lkRtMetaMem rt rm ⋆ R)) m)
        have haEv : (a &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar haSc
        have hmA_raw := hmA
        unfold LkHeapObj.atPtr at hmA; rw [hpayA] at hmA
        unfold LkObjPayload.atPtr at hmA; simp only [hmdA, ↓reduceIte] at hmA
        sym =>
          fsteps_nogrp
          ftactic =>
            refine lk_alloc_mpz_copy_call_wp hAllocLimbs haGt haSc hpayA hwfA hmdA hszA hlenMaxA
              hposA htopA hvalA (by framecalc using hmA_raw) (fun p m' hout => ?_)
            refine hQ p m' (Or.inr ?_)
            rw [hresA]
            exact lkNatOut_mono (fun m0 h0 =>
              sep_mono (P := LkNatMem a aVal ⋆ LkNatMem b bVal) (fun _ h => Or.inr h)
                (sep_cast h0 (by ac_rfl))) hout
  · have hbNe1 : b ≠ 1#64 := fun h => hb0 (hb1.mp h)
    have hbPos : 0 < bVal := Nat.pos_of_ne_zero hb0
    by_cases hbothSc : aVal ≤ lkMaxSmallNat ∧ bVal ≤ lkMaxSmallNat
    · obtain ⟨ha, hb⟩ := hbothSc
      have ⟨haSc, haU⟩ := haScP ha; have ⟨hbSc, hbU⟩ := hbScP hb
      have handNe0 : ((a &&& b) &&& 1#64) ≠ 0#64 := and_and_one_ne0 haSc hbSc
      have hshA : (a >>> (1 : BitVec 64)).toNat = aVal := bv64_shr1_toNat haU
      have hshB : (b >>> (1 : BitVec 64)).toNat = bVal := bv64_shr1_toNat hbU
      have hubNe0 : (b >>> (1 : BitVec 64)) ≠ 0#64 := fun hz => by
        rw [hz] at hshB; change 0 = bVal at hshB; omega
      let resVal := if wantMod = 0#64 then aVal / bVal else aVal % bVal
      have hresLe : resVal ≤ lkMaxSmallNat := by
        dsimp only [resVal]; split
        · exact Nat.le_trans (Nat.div_le_self _ _) ha
        · exact Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ hbPos)) hb
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (fun p m0 => p.1 = BitVec.ofNat 64 resVal ∧ m0 = m)
            (fun _ ⟨r, ⟨⟩⟩ m0 ⟨hr, hm0⟩ => ?_)
            (fun Jr hJr => ?_)
          · dsimp only at hr; subst r; subst m0
            sym =>
              fsteps
              ftactic =>
                refine Or.inr ?_
                unfold LkNatOut
                simp only [show (if wantMod = 0#64 then aVal / bVal else aVal % bVal) ≤
                  lkMaxSmallNat from hresLe, ↓reduceIte]
                exact ⟨by change (BitVec.ofNat 64 resVal <<< (1 : BitVec 64)) |||
                            (1 : BitVec 64) = _
                          exact lkBox_eq_shl1 _,
                  regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
          · by_cases hwm : wantMod = 0#64
            · have hresLt64 : resVal < 2 ^ 64 := by unfold lkMaxSmallNat at hresLe; omega
              have hdivEq : (a >>> (1 : BitVec 64)) / (b >>> (1 : BitVec 64)) =
                  BitVec.ofNat 64 resVal := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_udiv, hshA, hshB, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hresLt64]
                simp [resVal, hwm]
              sym => fsteps; tactic => exact ⟨by simpa [BitVec.ushiftRight_eq'] using hdivEq, rfl⟩
            · have hresLt64 : resVal < 2 ^ 64 := by unfold lkMaxSmallNat at hresLe; omega
              have hmodEq : (a >>> (1 : BitVec 64)) % (b >>> (1 : BitVec 64)) =
                  BitVec.ofNat 64 resVal := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_umod, hshA, hshB, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt hresLt64]
                simp [resVal, hwm]
              sym => fsteps; tactic => exact ⟨by simpa [BitVec.ushiftRight_eq'] using hmodEq, rfl⟩
    · have handEq0 : ((a &&& b) &&& 1#64) = 0#64 := by
        by_cases ha : aVal ≤ lkMaxSmallNat
        · exact and_and_one_eq0_right (hbMpzP (by omega))
        · exact and_and_one_eq0_left (haMpzP (by omega))
      by_cases hgtAB : bVal < aVal
      · have haGt : lkMaxSmallNat < aVal := by omega
        have hDisj : ((LkNatMem a aVal ⋆ LkNatMem b bVal) ⋆
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m := by
          rcases sep_or_l.mp (sep_cast hm (by ac_rfl) :
              (LkNatPairMem a b aVal bVal ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
            with hAl | hDj
          · rw [sep_pure_l, sep_pure_l] at hAl; omega
          · exact hDj
        obtain ⟨eA, maA, msA, mdA, lsA, lcA, haSc, hpayA, hwfA, hmdA, hszA, hlenMaxA, hposA, htopA,
          hvalA, hmA⟩ := lkNatMem_mpz_props haGt (sep_cast hDisj (by ac_rfl) :
            (LkNatMem a aVal ⋆ (LkNatMem b bVal ⋆ MultiHeapInv rt regs live ⋆
              lkRtMetaMem rt rm ⋆ R)) m)
        exact lk_nat_divmod_slow_wp Γ hBeq hBle hMalloc hFree hDivMod hFinish rt a b wantMod m
          Q X regs live rm aVal bVal R hbPos hgtAB haGt hbNe1 handEq0 hm hQ eA maA msA mdA lsA lcA
          haSc hpayA hwfA hmdA hszA hlenMaxA hposA htopA hvalA (by framecalc using hmA)
      · sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_call_spec hBeq ?_
            dsimp only [vals, Arg.val]
            refine ⟨aVal, bVal, MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R,
              by framecalc using hm, ?_⟩
            by_cases heq : aVal = bVal
            · simp only [heq, ↓reduceIte]
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group
                    (fun p m0 => p.1 = (if wantMod = 0#64 then 3#64 else 1#64) ∧ m0 = m)
                    (fun _ ⟨r, ⟨⟩⟩ m0 ⟨hr, hm0⟩ => by
                      dsimp only [Blocks.get, wp, vals, Arg.val] at hr ⊢
                      subst r; subst m0
                      refine hQ _ m (Or.inr ?_)
                      unfold LkNatOut
                      by_cases hwm : wantMod = 0#64
                      · have hdiv1 : aVal / bVal = 1 := by rw [heq, Nat.div_self hbPos]
                        simp only [hwm, ↓reduceIte, hdiv1,
                          show 1 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; omega]
                        exact ⟨by decide, regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
                      · have hmod0 : aVal % bVal = 0 := by rw [heq, Nat.mod_self]
                        simp only [hwm, ↓reduceIte, hmod0,
                          show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; omega]
                        exact ⟨by decide, regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩)
                    (fun J1 hJ1 => by
                      by_cases hwm : wantMod = 0#64
                      · sym => fsteps; tactic => simp [hwm]
                      · sym => fsteps; tactic => simp [hwm])
            · simp only [heq, ↓reduceIte]
              have hle : aVal ≤ bVal := by omega
              have hltAB : aVal < bVal := by omega
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_call_spec hBle ?_
                  dsimp only [vals, Arg.val]
                  refine ⟨aVal, bVal, MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R,
                    by framecalc using hm, ?_⟩
                  simp only [hle, ↓reduceIte]
                  by_cases hwm : wantMod = 0#64
                  · have hres0 : (if wantMod = 0#64 then aVal / bVal else aVal % bVal) = 0 := by
                      simp [hwm, Nat.div_eq_of_lt hltAB]
                    sym =>
                      fsteps
                      ftactic =>
                        refine Or.inr ?_
                        unfold LkNatOut
                        simp only [hres0, show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; omega,
                          ↓reduceIte]
                        exact ⟨by decide, regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
                  · have hresA : (if wantMod = 0#64 then aVal / bVal else aVal % bVal) = aVal := by
                      simp [hwm, Nat.mod_eq_of_lt hltAB]
                    have hDisj : ((LkNatMem a aVal ⋆ LkNatMem b bVal) ⋆
                        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m := by
                      rcases sep_or_l.mp (sep_cast hm (by ac_rfl) :
                          (LkNatPairMem a b aVal bVal ⋆
                            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
                        with hAl | hDj
                      · rw [sep_pure_l, sep_pure_l] at hAl; omega
                      · exact hDj
                    by_cases ha : aVal ≤ lkMaxSmallNat
                    · obtain ⟨haEq, haSc, _, _⟩ := lkNatMem_scalar_props (o := a)
                        (R := LkNatMem b bVal ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)
                        ha (sep_cast hDisj (by ac_rfl))
                      have haOdd : (a &&& 1#64) ≠ 0#64 := bne_iff_ne.mp haSc
                      sym =>
                        fsteps
                        ftactic =>
                          refine Or.inr ?_
                          unfold LkNatOut; simp only [hresA, ha, ↓reduceIte]
                          exact ⟨haEq, regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
                    · have haGt : lkMaxSmallNat < aVal := by omega
                      obtain ⟨eA, maA, msA, mdA, lsA, lcA, haSc, hpayA, hwfA, hmdA, hszA, hlenMaxA,
                        hposA, htopA, hvalA, hmA⟩ := lkNatMem_mpz_props haGt
                          (sep_cast hDisj (by ac_rfl) :
                            (LkNatMem a aVal ⋆ (LkNatMem b bVal ⋆ MultiHeapInv rt regs live ⋆
                              lkRtMetaMem rt rm ⋆ R)) m)
                      have haEv : (a &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar haSc
                      have hmA_raw := hmA
                      unfold LkHeapObj.atPtr at hmA; rw [hpayA] at hmA
                      unfold LkObjPayload.atPtr at hmA; simp only [hmdA, ↓reduceIte] at hmA
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine lk_alloc_mpz_copy_call_wp hAllocLimbs haGt haSc hpayA hwfA hmdA
                            hszA hlenMaxA hposA htopA hvalA (by framecalc using hmA_raw)
                            (fun p m' hout => ?_)
                          refine hQ p m' (Or.inr ?_)
                          rw [hresA]
                          exact lkNatOut_mono (fun m0 h0 =>
                            sep_mono (P := LkNatMem a aVal ⋆ LkNatMem b bVal) (fun _ h => Or.inr h)
                              (sep_cast h0 (by ac_rfl))) hout

theorem lk_nat_div_wp (Γ : Env)
    (hDivMod : Γ.Has "lk_nat_divmod" lkNatDivModSpec) :
    ∀ xs m Q X, lkNatDivSpec xs m Q X → Func.wp Γ lk_nat_div.body xs m Q X := by
  rintro ⟨rt, _pool, a, b, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, bVal, R, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_div, lk_nat_div_body]
  refine wp_call_spec hDivMod ?_
  dsimp only [vals, Arg.val]
  refine ⟨regs, live, rm, aVal, bVal, R, hm, fun p m' hout => ?_⟩
  dsimp only [wp]; exact hQ p m' (by simpa using hout)

theorem lk_nat_mod_wp (Γ : Env)
    (hDivMod : Γ.Has "lk_nat_divmod" lkNatDivModSpec) :
    ∀ xs m Q X, lkNatModSpec xs m Q X → Func.wp Γ lk_nat_mod.body xs m Q X := by
  rintro ⟨rt, _pool, a, b, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, bVal, R, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_mod, lk_nat_mod_body]
  refine wp_call_spec hDivMod ?_
  dsimp only [vals, Arg.val]
  refine ⟨regs, live, rm, aVal, bVal, R, hm, fun p m' hout => ?_⟩
  dsimp only [wp]; exact hQ p m' (by simpa using hout)

end

/-! ## 4. WP Proof: `lk_nat_gcd` -/

private theorem nat_gcd_mod_step (u v : Nat) : Nat.gcd v (u % v) = Nat.gcd u v := by
  rw [Nat.gcd_comm v (u % v), ← Nat.gcd_rec v u, Nat.gcd_comm]

private theorem limbsVal_take_pos_of_top {xs : List (BitVec 64)} {n : Nat}
    (hnPos : 0 < n) (hnLe : n ≤ xs.length) (htop : xs[n - 1]! ≠ 0#64) :
    0 < limbsVal (xs.take n) := by
  have htkLen : (xs.take n).length = n := List.length_take_of_le hnLe
  have hne : xs.take n ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast : (xs.take n).getLast hne ≠ 0#64 := by
    rw [List.getLast_eq_getElem]
    have hidx : (xs.take n).length - 1 < (xs.take n).length := by omega
    have hge : (xs.take n)[(xs.take n).length - 1]'hidx = xs[n - 1]'(by omega) := by
      simp [List.getElem_take, htkLen]
    rw [hge]; simpa [getElem!_pos xs (n - 1) (by omega)] using htop
  exact Nat.lt_of_lt_of_le Nat.one_le_two_pow (limbsVal_ge_pow_of_nonzero_last hne hlast)

private theorem lk_gcd_iter_step_wp {Γ : Env}
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {up wp0 qpRaw rpRaw qp rp nuL nvL : BitVec 64}
    {mVal aVal bVal : Nat} {uXsL wXsL qXsL rXsL : List (BitVec 64)}
    {FrameBase : Mem 64 → Prop} {mL : Mem 64} {Q : Post [i64]} {X : XPost}
    {L : Cont [i64, i64]}
    (hqpEq : qpRaw = qp) (hrpEq : rpRaw = rp)
    (hmMax : mVal < lkMaxMpzLimbs)
    (hnuLP : 0 < nuL.toNat) (hnuLLe : nuL.toNat ≤ mVal)
    (hnvPosL : 0 < nvL.toNat) (hnvLLe : nvL.toNat ≤ mVal)
    (huLL : uXsL.length = mVal) (hwLL : wXsL.length = mVal)
    (hqLL : qXsL.length = mVal) (hrLL : rXsL.length = mVal)
    (hwTopL : wXsL[nvL.toNat - 1]! ≠ 0#64)
    (hgcdInv : Nat.gcd (limbsVal (uXsL.take nuL.toNat)) (limbsVal (wXsL.take nvL.toNat)) =
      Nat.gcd aVal bVal)
    (hmL : (array64 up uXsL ⋆ array64 wp0 wXsL ⋆ array64 qp qXsL ⋆ array64 rp rXsL ⋆ FrameBase) mL)
    (hCont : ∀ (nr : Nat) (uXs2 wXs2 qXs' rXs' : List (BitVec 64)) (mL3 : Mem 64),
      nr ≤ mVal → uXs2.length = mVal → wXs2.length = mVal → qXs'.length = mVal →
      rXs'.length = mVal →
      limbsVal (wXs2.take nr) < limbsVal (wXsL.take nvL.toNat) →
      (0 < nr → wXs2[nr - 1]! ≠ 0#64) →
      Nat.gcd (limbsVal (uXs2.take nvL.toNat)) (limbsVal (wXs2.take nr)) = Nat.gcd aVal bVal →
      (array64 up uXs2 ⋆ array64 wp0 wXs2 ⋆ array64 qp qXs' ⋆ array64 rp rXs' ⋆ FrameBase) mL3 →
      L (nvL, BitVec.ofNat 64 nr, ()) mL3) :
    wp Γ Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
      (Arg.var up, Arg.var nuL, Arg.var wp0, Arg.var nvL, Arg.var qpRaw, Arg.var rpRaw, ())
      (fun _ => .call (as := [i64, i64]) (bs := [i64]) "bn_trim" (Arg.var rpRaw, Arg.var nvL, ())
        (fun nr => .call (as := [i64, i64, i64]) (bs := []) "bn_copy"
          (Arg.var up, Arg.var wp0, Arg.var nvL, ())
          (fun _ => .call (as := [i64, i64, i64]) (bs := []) "bn_copy"
            (Arg.var wp0, Arg.var rpRaw, Arg.var nr.1, ())
            (fun _ => .jump L (Arg.var nvL, Arg.var nr.1, ())))))) mL := by
  subst qpRaw; subst rpRaw
  have hvValPos : 0 < limbsVal (wXsL.take nvL.toNat) :=
    limbsVal_take_pos_of_top hnvPosL (by omega) hwTopL
  refine wp_call_spec hDivMod ?_
  dsimp only [vals, Arg.val]
  refine ⟨uXsL, wXsL, qXsL, rXsL, FrameBase, hnuLP, hnvPosL, by omega, by omega, by omega,
    by omega, hwTopL, by framecalc using hmL, ?_⟩
  intro qXs' rXs' mL1 hqL' hrL' _ hrVal hmL1
  have hqL1 : qXs'.length = mVal := hqL'.trans hqLL
  have hrL1 : rXs'.length = mVal := hrL'.trans hrLL
  refine wp_call_spec hTrim ?_
  dsimp only [vals, Arg.val]
  refine ⟨rXs', array64 up uXsL ⋆ array64 wp0 wXsL ⋆ array64 qp qXs' ⋆ FrameBase,
    by omega, by framecalc using hmL1, ?_⟩
  let nr := trimLenLoop rXs' nvL.toNat
  have hnrLe : nr ≤ nvL.toNat := trimLenLoop_le rXs' nvL.toNat
  have hnrTo : (BitVec.ofNat 64 nr).toNat = nr := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hmMax; omega)]
  have hnrVal : limbsVal (rXs'.take nr) =
      limbsVal (uXsL.take nuL.toNat) % limbsVal (wXsL.take nvL.toNat) := by
    rw [← hrVal]; exact limbsVal_trimLenLoop rXs' nvL.toNat (by omega)
  refine wp_call_spec hCopy ?_
  dsimp only [vals, Arg.val]
  refine ⟨uXsL, wXsL, array64 qp qXs' ⋆ array64 rp rXs' ⋆ FrameBase,
    by omega, by omega, by framecalc using hmL1, ?_⟩
  intro mL2 hmL2
  let uXs2 := wXsL.take nvL.toNat ++ uXsL.drop nvL.toNat
  have huL2 : uXs2.length = mVal := by
    dsimp only [uXs2]; rw [List.length_append, List.length_take_of_le (by omega), List.length_drop,
      huLL]; omega
  have huVal2 : limbsVal (uXs2.take nvL.toNat) = limbsVal (wXsL.take nvL.toNat) := by
    dsimp only [uXs2]
    rw [List.take_append_of_le_length
          (by rw [List.length_take_of_le (by omega)]; exact Nat.le_refl _),
      List.take_take, Nat.min_self]
  refine wp_call_spec hCopy ?_
  dsimp only [vals, Arg.val]
  refine ⟨wXsL, rXs', array64 up uXs2 ⋆ array64 qp qXs' ⋆ FrameBase,
    by rw [hnrTo]; omega, by rw [hnrTo]; omega, by framecalc using hmL2, ?_⟩
  intro mL3 hmL3
  let wXs2 := rXs'.take nr ++ wXsL.drop nr
  have hwL2 : wXs2.length = mVal := by
    dsimp only [wXs2]; rw [List.length_append, List.length_take_of_le (by omega), List.length_drop,
      hwLL]; omega
  have hwVal2 : limbsVal (wXs2.take nr) =
      limbsVal (uXsL.take nuL.toNat) % limbsVal (wXsL.take nvL.toNat) := by
    dsimp only [wXs2]
    rw [List.take_append_of_le_length
          (by rw [List.length_take_of_le (by omega)]; exact Nat.le_refl _),
      List.take_take, Nat.min_self, hnrVal]
  have hwTop2 : 0 < nr → wXs2[nr - 1]! ≠ 0#64 := fun hpos => by
    have hnz := trimLenLoop_nonzero rXs' nvL.toNat hpos
    have hlt : nr - 1 < (rXs'.take nr).length := by rw [List.length_take_of_le (by omega)]; omega
    have hget : wXs2[nr - 1]! = rXs'[nr - 1]! := by
      rw [getElem!_pos wXs2 (nr - 1) (by omega), getElem!_pos rXs' (nr - 1) (by omega)]
      dsimp only [wXs2]; rw [List.getElem_append_left hlt, List.getElem_take]
    rw [hget]; exact hnz
  rw [hnrTo] at hmL3
  dsimp only [wp, vals, Arg.val]
  exact hCont nr uXs2 wXs2 qXs' rXs' mL3 (by omega) huL2 hwL2 hqL1 hrL1
    (by rw [hwVal2]; exact Nat.mod_lt _ hvValPos) hwTop2
    (by rw [huVal2, hwVal2, nat_gcd_mod_step, hgcdInv]) (by framecalc using hmL3)

private theorem lk_gcd_finish_wp {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    {rt up wp0 nuL : BitVec 64} {regs regs2 : List RegionEntry} {live : AllocMap}
    {rm : LkRtMeta} {mVal ucap wcap aVal bVal : Nat}
    {uXsL wXsL qXsL rXsL : List (BitVec 64)} {Rpair : Mem 64 → Prop} {mL : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hgeom : SameRegionsGeom regs regs2)
    (hupNe : up ≠ 0#64) (hupMod : up.toNat % 16 = 0) (hupNone : live up = none)
    (hwpNe : wp0 ≠ 0#64) (hwpNeUp : wp0 ≠ up) (hwpNone : live wp0 = none)
    (hmMax : mVal < lkMaxMpzLimbs) (hnuLLe : nuL.toNat ≤ mVal)
    (huLL : uXsL.length = mVal) (hwLL : wXsL.length = mVal)
    (hqLL : qXsL.length = mVal) (hrLL : rXsL.length = mVal)
    (hucapGe : mVal * 8 ≤ ucap) (hucapLe : ucap ≤ 2 ^ 64)
    (hwcapGe : (3 * mVal) * 8 ≤ wcap) (hwcapLe : wcap ≤ 2 ^ 64)
    (hgcdEnd : limbsVal (uXsL.take nuL.toNat) = Nat.gcd aVal bVal)
    (hmL : (array64 up uXsL ⋆ array64 wp0 wXsL ⋆
      array64 (wp0 + BitVec.ofNat 64 (mVal * 8)) qXsL ⋆
      array64 (wp0 + BitVec.ofNat 64 (mVal * 8) + BitVec.ofNat 64 (mVal * 8)) rXsL ⋆
      region (up + BitVec.ofNat 64 (mVal * 8)) (ucap - mVal * 8) ⋆
      region (wp0 + BitVec.ofNat 64 ((3 * mVal) * 8)) (wcap - (3 * mVal) * 8) ⋆
      MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live up ucap) wp0 wcap) ⋆
      lkRtMetaMem rt rm ⋆ Rpair) mL)
    (hQ : ∀ p m', LkNatOutOomG rt regs live rm (Nat.gcd aVal bVal) p Rpair m' → Q (p, ()) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var wp0, ())
      (fun _ => .call (as := [i64, i64, i64]) (bs := [i64]) "lk_finish_mpz_limbs"
        (Arg.var rt, Arg.var up, Arg.var nuL, ()) (fun p => .ret (Arg.var p.1, ())))) mL := by
  have hmWreg : (region wp0 wcap ⋆
      (array64 up uXsL ⋆ region (up + BitVec.ofNat 64 (mVal * 8)) (ucap - mVal * 8) ⋆
       MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live up ucap) wp0 wcap) ⋆
       lkRtMetaMem rt rm ⋆ Rpair)) mL := by
    have hjoinW : (array64 wp0 (wXsL ++ qXsL ++ rXsL) ⋆
        region (wp0 + BitVec.ofNat 64 ((wXsL ++ qXsL ++ rXsL).length * 8))
          (wcap - (wXsL ++ qXsL ++ rXsL).length * 8) ⋆
        (array64 up uXsL ⋆ region (up + BitVec.ofNat 64 (mVal * 8)) (ucap - mVal * 8) ⋆
         MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live up ucap) wp0 wcap) ⋆
         lkRtMetaMem rt rm ⋆ Rpair)) mL := by
      rw [array64_append, array64_append, List.length_append, List.length_append,
        List.length_append, hwLL, hqLL, hrLL,
        show mVal + mVal + mVal = 3 * mVal by omega,
        show BitVec.ofNat 64 (8 * mVal) = BitVec.ofNat 64 (mVal * 8) by rw [Nat.mul_comm],
        show BitVec.ofNat 64 (8 * (mVal + mVal)) =
          BitVec.ofNat 64 (mVal * 8) + BitVec.ofNat 64 (mVal * 8) by
          rw [← BitVec.ofNat_add]; congr 1; omega, ← BitVec.add_assoc]
      framecalc using hmL
    exact array64_tail_to_region (by simp [hwLL, hqLL, hrLL]; omega) hwcapLe hjoinW
  refine wp_call_spec hFree ?_
  dsimp only [vals, Arg.val]
  refine ⟨regs2, AllocMap.insert (AllocMap.insert live up ucap) wp0 wcap,
    array64 up uXsL ⋆ region (up + BitVec.ofNat 64 (mVal * 8)) (ucap - mVal * 8) ⋆
    lkRtMetaMem rt rm ⋆ Rpair, ?_⟩
  simp only [hwpNe, ↓reduceIte]
  refine ⟨wcap, AllocMap.insert_self _ wp0 wcap, by framecalc using hmWreg, ?_⟩
  intro regs3 mEnd hgeom3 hmEnd
  have hwpNoneIns : AllocMap.insert live up ucap wp0 = none := by
    rw [AllocMap.insert_ne live hwpNeUp]; exact hwpNone
  rw [AllocMap.erase_insert_of_none hwpNoneIns] at hmEnd
  have hshr := array64_shrink_prefix (k := nuL.toNat) (by omega) (by rw [huLL]; exact hucapGe)
    hucapLe (by rw [huLL]; framecalc using hmEnd :
      (array64 up uXsL ⋆ region (up + BitVec.ofNat 64 (uXsL.length * 8)) (ucap - uXsL.length * 8) ⋆
       (MultiHeapInv rt regs3 (AllocMap.insert live up ucap) ⋆ lkRtMetaMem rt rm ⋆ Rpair)) mEnd)
  have htkL : (uXsL.take nuL.toNat).length = nuL.toNat := List.length_take_of_le (by omega)
  refine wp_call_spec hFinish ?_
  dsimp only [vals, Arg.val]
  refine ⟨regs, regs3, live, rm, uXsL.take nuL.toNat, ucap, Nat.gcd aVal bVal, Rpair,
    sameRegionsGeom_trans hgeom hgeom3, hupNe, hupMod, hupNone, htkL.symm,
    by omega, by rw [htkL]; omega, hucapLe, hgcdEnd, by rw [htkL]; framecalc using hshr, ?_⟩
  intro p m' hout; dsimp only [wp]; exact hQ p m' (Or.inr hout)

private theorem lk_gcd_while_wp {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    {rt up wp0 qpRaw rpRaw nuInit nvInit : BitVec 64}
    {regs regs2 : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {mVal ucap wcap aVal bVal : Nat}
    {uXs1 wXs1 qXs0 rXs0 : List (BitVec 64)} {Rpair : Mem 64 → Prop} {m4 : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hgeom : SameRegionsGeom regs regs2)
    (hqpE : qpRaw = wp0 + BitVec.ofNat 64 (mVal * 8))
    (hrpE : rpRaw = wp0 + BitVec.ofNat 64 (mVal * 8) + BitVec.ofNat 64 (mVal * 8))
    (hupNe : up ≠ 0#64) (hupMod : up.toNat % 16 = 0) (hupNone : live up = none)
    (hwpNe : wp0 ≠ 0#64) (hwpNeUp : wp0 ≠ up) (hwpNone : live wp0 = none)
    (hmMax : mVal < lkMaxMpzLimbs)
    (hnuP : 0 < nuInit.toNat) (hnuLe : nuInit.toNat ≤ mVal) (hnvLe : nvInit.toNat ≤ mVal)
    (huL1 : uXs1.length = mVal) (hwL1 : wXs1.length = mVal)
    (hqL0 : qXs0.length = mVal) (hrL0 : rXs0.length = mVal)
    (hwTop1 : 0 < nvInit.toNat → wXs1[nvInit.toNat - 1]! ≠ 0#64)
    (hgcd0 : Nat.gcd (limbsVal (uXs1.take nuInit.toNat)) (limbsVal (wXs1.take nvInit.toNat)) =
      Nat.gcd aVal bVal)
    (hucapGe : mVal * 8 ≤ ucap) (hucapLe : ucap ≤ 2 ^ 64)
    (hwcapGe : (3 * mVal) * 8 ≤ wcap) (hwcapLe : wcap ≤ 2 ^ 64)
    (hm4 : (array64 up uXs1 ⋆ array64 wp0 wXs1 ⋆
      array64 (wp0 + BitVec.ofNat 64 (mVal * 8)) qXs0 ⋆
      array64 (wp0 + BitVec.ofNat 64 (mVal * 8) + BitVec.ofNat 64 (mVal * 8)) rXs0 ⋆
      (region (up + BitVec.ofNat 64 (mVal * 8)) (ucap - mVal * 8) ⋆
       region (wp0 + BitVec.ofNat 64 ((3 * mVal) * 8)) (wcap - (3 * mVal) * 8) ⋆
       MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live up ucap) wp0 wcap) ⋆
       lkRtMetaMem rt rm ⋆ Rpair)) m4)
    (hQ : ∀ p m', LkNatOutOomG rt regs live rm (Nat.gcd aVal bVal) p Rpair m' → Q (p, ()) m') :
    wp Γ Q X (.group (fun Ls => Blocks.cons (fun (st : Tup Val [i64, i64]) =>
      .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var st.2.1, Arg.imm 0#64, ())) (fun c =>
        .jnz (Arg.var c.1)
          (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := []) "bn_divmod"
            (Arg.var up, Arg.var st.1, Arg.var wp0, Arg.var st.2.1,
             Arg.var qpRaw, Arg.var rpRaw, ())
            (fun _ => .call (as := [i64, i64]) (bs := [i64]) "bn_trim"
              (Arg.var rpRaw, Arg.var st.2.1, ())
              (fun nr => .call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                (Arg.var up, Arg.var wp0, Arg.var st.2.1, ())
                (fun _ => .call (as := [i64, i64, i64]) (bs := []) "bn_copy"
                  (Arg.var wp0, Arg.var rpRaw, Arg.var nr.1, ())
                  (fun _ => .jump Ls.1 (Arg.var st.2.1, Arg.var nr.1, ()))))))
          (.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (Arg.var rt, Arg.var wp0, ())
            (fun _ => .call (as := [i64, i64, i64]) (bs := [i64]) "lk_finish_mpz_limbs"
              (Arg.var rt, Arg.var up, Arg.var st.1, ())
              (fun p => .ret (Arg.var p.1, ())))))) Blocks.nil)
      (fun Ls => .jump Ls.1 (Arg.var nuInit, Arg.var nvInit, ()))) m4 := by
  let qp := wp0 + BitVec.ofNat 64 (mVal * 8)
  let rp := qp + BitVec.ofNat 64 (mVal * 8)
  let Frame := region (up + BitVec.ofNat 64 (mVal * 8)) (ucap - mVal * 8) ⋆
    region (wp0 + BitVec.ofNat 64 ((3 * mVal) * 8)) (wcap - (3 * mVal) * 8) ⋆
    MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live up ucap) wp0 wcap) ⋆
    lkRtMetaMem rt rm ⋆ Rpair
  refine wp_while_record (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List (BitVec 64) × List (BitVec 64) ×
      List (BitVec 64) × List (BitVec 64))
    (fun st => (st.1, st.2.1, ())) (fun st => limbsVal (st.2.2.2.1.take st.2.1.toNat))
    (fun st => 0 < st.1.toNat ∧ st.1.toNat ≤ mVal ∧ st.2.1.toNat ≤ mVal ∧
      st.2.2.1.length = mVal ∧ st.2.2.2.1.length = mVal ∧ st.2.2.2.2.1.length = mVal ∧
      st.2.2.2.2.2.length = mVal ∧
      (0 < st.2.1.toNat → st.2.2.2.1[st.2.1.toNat - 1]! ≠ 0#64) ∧
      Nat.gcd (limbsVal (st.2.2.1.take st.1.toNat)) (limbsVal (st.2.2.2.1.take st.2.1.toNat)) =
        Nat.gcd aVal bVal)
    (fun st => array64 up st.2.2.1 ⋆ array64 wp0 st.2.2.2.1 ⋆ array64 qp st.2.2.2.2.1 ⋆
      array64 rp st.2.2.2.2.2) Frame
    (fun _L hL => by
      dsimp only [wp, vals, Arg.val]
      exact hL (nuInit, nvInit, uXs1, wXs1, qXs0, rXs0) m4
        ⟨hnuP, hnuLe, hnvLe, huL1, hwL1, hqL0, hrL0, hwTop1, hgcd0⟩
        (by dsimp only [Frame, qp, rp]; framecalc using hm4))
    fun _L ⟨nuL, nvL, uXsL, wXsL, qXsL, rXsL⟩ mL
      ⟨hnuLP, hnuLLe, hnvLLe, huLL, hwLL, hqLL, hrLL, hwLTop, hgcdInv⟩ hmL ih => ?_
  dsimp only [Blocks.get]
  by_cases hnvPosL : 0 < nvL.toNat
  · have hugt : (0#64 : BitVec 64).ult nvL = true := by unfold BitVec.ult; simp [hnvPosL]
    refine FC.Head.head_wp_cmp_ugt rfl rfl
      ⟨fun _ => ?_, fun hf => absurd (hugt.symm.trans hf) (by decide)⟩
    refine lk_gcd_iter_step_wp hDivMod hTrim hCopy hqpE hrpE hmMax hnuLP hnuLLe hnvPosL hnvLLe
      huLL hwLL hqLL hrLL (hwLTop hnvPosL) hgcdInv hmL
      fun nr uXs2 wXs2 qXs' rXs' mL3 hnrLe huL2 hwL2 hqL1 hrL1 hdec hwTop2 hgcd2 hmL3 => ?_
    have hnrLt64 : nr < 2 ^ 64 := by unfold lkMaxMpzLimbs at hmMax; omega
    have hnrTo : (BitVec.ofNat 64 nr).toNat = nr := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnrLt64]
    exact ih (nvL, BitVec.ofNat 64 nr, uXs2, wXs2, qXs', rXs') mL3
      (by show limbsVal (wXs2.take (BitVec.ofNat 64 nr).toNat) < limbsVal (wXsL.take nvL.toNat)
          rw [hnrTo]; exact hdec)
      ⟨hnvPosL, hnvLLe, by rw [hnrTo]; exact hnrLe, huL2, hwL2, hqL1, hrL1,
       fun h => by rw [hnrTo] at h ⊢; exact hwTop2 h,
       by show Nat.gcd (limbsVal (uXs2.take nvL.toNat))
            (limbsVal (wXs2.take (BitVec.ofNat 64 nr).toNat)) = Nat.gcd aVal bVal
          rw [hnrTo]; exact hgcd2⟩ hmL3
  · have hugt : (0#64 : BitVec 64).ult nvL = false := by unfold BitVec.ult; simp [hnvPosL]
    have hnv0 : nvL.toNat = 0 := by omega
    have hgcdEnd : limbsVal (uXsL.take nuL.toNat) = Nat.gcd aVal bVal := by
      rw [hnv0, limbsVal_take_zero, Nat.gcd_zero_right] at hgcdInv; exact hgcdInv
    refine FC.Head.head_wp_cmp_ugt rfl rfl
      ⟨fun ht => absurd (ht.symm.trans hugt) (by decide), fun _ => ?_⟩
    exact lk_gcd_finish_wp hFree hFinish hgeom hupNe hupMod hupNone hwpNe hwpNeUp hwpNone
      hmMax hnuLLe huLL hwLL hqLL hrLL hucapGe hucapLe hwcapGe hwcapLe hgcdEnd
      (by dsimp only [Frame, qp, rp] at hmL; framecalc using hmL) hQ

private theorem lk_gcd_copy_mpz_wp {Γ : Env}
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    {dst o : BitVec 64} {nVal mVal oVal : Nat} {dstXs : List (BitVec 64)}
    {G : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost} {J : Cont []}
    (hoGt : lkMaxSmallNat < oVal) (_hnPos : 0 < nVal) (hnLeM : nVal ≤ mVal)
    (_hmMax : mVal < lkMaxMpzLimbs) (hdstL : dstXs.length = mVal)
    (hnEq : nVal = limbLenNat oVal)
    (hm : (LkNatMem o oVal ⋆ array64 dst dstXs ⋆ G) m)
    (hJ : ∀ xs1 m', xs1.length = mVal → limbsVal (xs1.take nVal) = oVal →
      xs1[nVal - 1]! ≠ 0#64 → (LkNatMem o oVal ⋆ array64 dst xs1 ⋆ G) m' → J () m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var o, Arg.imm 16#64, ())) (fun p1 =>
      .load i64 (Arg.var p1.1) (fun d =>
        .call (as := [i64, i64, i64]) (bs := []) "bn_copy"
          (Arg.var dst, Arg.var d, Arg.var (BitVec.ofNat 64 nVal), ())
          (fun _ => .jump J ())))) m := by
  obtain ⟨e, ma, ms, md, ls, lc, hsc, hpay, hwf, hmd, hsz, hmax, hpos, htop, hval, hmE⟩ :=
    lkNatMem_mpz_props (o := o) (R := array64 dst dstXs ⋆ G) hoGt (sep_cast hm (by ac_rfl))
  have hlen : ls.length = nVal := by
    have h1 := limbLenNat_eq_of_nonzero_last hpos htop; rw [hval] at h1; omega
  have hnLt64 : nVal < 2 ^ 64 := by unfold lkMaxMpzLimbs at hmax; omega
  have hnTo : (BitVec.ofNat 64 nVal).toNat = nVal := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt64]
  unfold LkHeapObj.atPtr at hmE; rw [hpay] at hmE
  unfold LkObjPayload.atPtr at hmE; simp only [hmd, ↓reduceIte] at hmE
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_spec hCopy ?_
      dsimp only [vals, Arg.val]
      refine ⟨dstXs, ls,
        LeanObjHdr.bytesRep.atPtr o e.hdr ⋆ cell (t := i32) (o + 8#64) ma ⋆
        cell (t := i32) (o + 12#64) ms ⋆ cell64 (o + 16#64) md ⋆
        region (o + 24#64) (e.cap - 24) ⋆
        region (md + BitVec.ofNat 64 (ls.length * 8)) (lc - ls.length * 8) ⋆ G,
        by rw [hnTo, hdstL]; exact hnLeM, by rw [hnTo, hlen]; exact Nat.le_refl _,
        by framecalc using hmE, ?_⟩
      intro m' hm'
      rw [hnTo, ← hlen, List.take_length] at hm'
      dsimp only [wp]
      refine hJ (ls ++ dstXs.drop ls.length) m'
        (by rw [List.length_append, List.length_drop, hdstL, hlen]; omega)
        (by rw [← hlen, List.take_append_of_le_length (Nat.le_refl _), List.take_length, hval])
        (by rw [← hlen, getElem!_pos _ (ls.length - 1)
              (by rw [List.length_append, List.length_drop, hdstL, hlen]; omega),
              List.getElem_append_left (by omega)]
            simpa [getElem!_pos ls (ls.length - 1) (by omega)] using htop) ?_
      have hE : (e.atPtr o ⋆ (array64 dst (ls ++ dstXs.drop ls.length) ⋆ G)) m' := by
        unfold LkHeapObj.atPtr; rw [hpay]; unfold LkObjPayload.atPtr
        simp only [hmd, ↓reduceIte]; framecalc using hm'
      exact sep_cast (lkNatMem_of_mpz hoGt hsc hpay hwf hmd hsz hmax hpos htop hval hE) (by ac_rfl)

private theorem lk_nat_gcd_slow_wp (Γ : Env)
    (hBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    (rt pool a b : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
    (aVal bVal : Nat) (R : Mem 64 → Prop)
    (haPos : 0 < aVal) (hbPos : 0 < bVal) (hneAB : aVal ≠ bVal)
    (haNe1 : a ≠ 1#64) (hbNe1 : b ≠ 1#64) (handEq0 : ((a &&& b) &&& 1#64) = 0#64)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R) m)
    (hQ : ∀ p m',
      LkNatOutOomG rt regs live rm (Nat.gcd aVal bVal) p (LkNatPairMem a b aVal bVal ⋆ R) m' →
      Q (p, ()) m') :
    Func.wp Γ lk_nat_gcd.body (rt, pool, a, b, ()) m Q X := by
  dsimp only [Func.wp, lk_nat_gcd, lk_nat_gcd_body]
  have hDisj : ((LkNatMem a aVal ⋆ LkNatMem b bVal) ⋆
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m := by
    rcases sep_or_l.mp (sep_cast hm (by ac_rfl) :
        (LkNatPairMem a b aVal bVal ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
      with hAl | hDj
    · rw [sep_pure_l, sep_pure_l] at hAl; omega
    · exact hDj
  have hExt : ∀ (o : BitVec 64) (v : Nat) (G : Mem 64 → Prop) (m0 : Mem 64),
      0 < v → (LkNatMem o v ⋆ G) m0 →
      ∃ nv : Nat, 0 < nv ∧ nv < lkMaxMpzLimbs ∧ nv = limbLenNat v ∧
        (v ≤ lkMaxSmallNat → nv = 1 ∧ (o &&& 1#64) ≠ 0#64 ∧ (o >>> (1 : BitVec 64)).toNat = v ∧
          (o >>> (1 : BitVec 64)) ≠ 0#64) ∧
        (lkMaxSmallNat < v → (o &&& 1#64) = 0#64 ∧
          ∃ (e : LkHeapObj) (ma ms : BitVec 32) (md : BitVec 64) (ls : List (BitVec 64)) (lc : Nat),
            e.pay = .mpz ma ms md ls lc ∧ md ≠ 0#64 ∧ ms.toNat = ls.length ∧ ls.length = nv ∧
            (e.atPtr o ⋆ G) m0) := by
    intro o v G m0 hvPos hmv
    by_cases hs : v ≤ lkMaxSmallNat
    · obtain ⟨_, hsc, hu, _⟩ := lkNatMem_scalar_props hs hmv
      have hsh : (o >>> (1 : BitVec 64)).toNat = v := bv64_shr1_toNat hu
      have hll : 1 = limbLenNat v := by
        have hvNe : (o >>> (1 : BitVec 64)) ≠ 0#64 := fun hz => by
          rw [hz] at hsh; change 0 = v at hsh; omega
        have h := limbLenNat_eq_of_nonzero_last (xs := [o >>> (1 : BitVec 64)]) (by simp)
          (by simpa using hvNe)
        rw [limbsVal_singleton, hsh] at h; exact h
      refine ⟨1, Nat.zero_lt_one, by unfold lkMaxMpzLimbs; decide, hll,
        fun _ => ⟨rfl, bne_iff_ne.mp hsc, hsh,
          fun hz => by rw [hz] at hsh; change 0 = v at hsh; omega⟩,
        fun hgt => by omega⟩
    · obtain ⟨e, ma, ms, md, ls, lc, hsc, hpay, _, hmd, hsz, hmax, hpos, htop, hval, hmE⟩ :=
        lkNatMem_mpz_props (by omega) hmv
      exact ⟨ls.length, hpos, hmax, hval ▸ limbLenNat_eq_of_nonzero_last hpos htop,
        fun hle => by omega,
        fun _ => ⟨and_one_eq_zero_of_not_scalar hsc, e, ma, ms, md, ls, lc,
          hpay, hmd, hsz, rfl, hmE⟩⟩
  obtain ⟨nuVal, hnuPos, hnuMax, hnuEq, hnuSc, hnuMpz⟩ :=
    hExt a aVal (LkNatMem b bVal ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m haPos
      (sep_cast hDisj (by ac_rfl))
  obtain ⟨nvVal, hnvPos, hnvMax, hnvEq, hnvSc, hnvMpz⟩ :=
    hExt b bVal (LkNatMem a aVal ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m hbPos
      (sep_cast hDisj (by ac_rfl))
  let mVal := max nuVal nvVal
  have hmMax : mVal < lkMaxMpzLimbs := Nat.max_lt.mpr ⟨hnuMax, hnvMax⟩
  have hnuTo : (BitVec.ofNat 64 nuVal).toNat = nuVal := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hnuMax; omega)]
  have hnvTo : (BitVec.ofNat 64 nvVal).toNat = nvVal := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hnvMax; omega)]
  have hmTo : (BitVec.ofNat 64 mVal).toNat = mVal := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hmMax; omega)]
  have hnuNe0 : BitVec.ofNat 64 nuVal ≠ 0#64 := fun hz => by
    have := congrArg BitVec.toNat hz; rw [hnuTo] at this; change nuVal = 0 at this; omega
  have hnvNe0 : BitVec.ofNat 64 nvVal ≠ 0#64 := fun hz => by
    have := congrArg BitVec.toNat hz; rw [hnvTo] at this; change nvVal = 0 at this; omega
  have hmNotGt : (0x0FFFFFFF#64 : BitVec 64).ult (BitVec.ofNat 64 mVal) = false := by
    unfold BitVec.ult; rw [hmTo]; unfold lkMaxMpzLimbs at hmMax
    simp [show ¬ 0x0FFFFFFF < mVal by omega]
  have hshlM : (BitVec.ofNat 64 mVal <<< (3 : BitVec 64)).toNat = mVal * 8 := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hmTo,
      show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl,
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hmMax; omega)]
  have hshl3M : ((3#64 * BitVec.ofNat 64 mVal) <<< (3 : BitVec 64)).toNat = (3 * mVal) * 8 := by
    have h3m : (3#64 * BitVec.ofNat 64 mVal).toNat = 3 * mVal := by
      rw [BitVec.toNat_mul, show (3#64 : BitVec 64).toNat = 3 from rfl, hmTo,
        Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hmMax; omega)]
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, h3m,
      show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl,
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hmMax; omega)]
  have hmShlNat : BitVec.ofNat 64 mVal <<< (3 : Nat) = BitVec.ofNat 64 (mVal * 8) :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_shiftLeft, hmTo, Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl,
        BitVec.toNat_ofNat])
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_call_spec hBeq ?_
      dsimp only [vals, Arg.val]
      refine ⟨aVal, bVal, MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R,
        by framecalc using hm, ?_⟩
      simp only [hneAB, ↓reduceIte]
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (fun p m0 => p.1 = BitVec.ofNat 64 nuVal ∧ m0 = m)
            (fun _ ⟨nu0, ⟨⟩⟩ m0 ⟨hnu0, hm0⟩ => ?_)
            (fun Ju hJu => by
              by_cases ha : aVal ≤ lkMaxSmallNat
              · obtain ⟨h1, haOdd, _, _⟩ := hnuSc ha
                sym => fsteps; tactic => exact ⟨by simp [h1], rfl⟩
              · obtain ⟨haEv, eA, maA, msA, mdA, lsA, lcA, hpayA, hmdA, hszA, hlenA, hmEA⟩ :=
                  hnuMpz (by omega)
                have hmsEq : msA.setWidth 64 = BitVec.ofNat 64 nuVal :=
                  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth,
                    Nat.mod_eq_of_lt (by have := msA.isLt; omega), hszA, hlenA, hnuTo])
                unfold LkHeapObj.atPtr at hmEA; rw [hpayA] at hmEA
                unfold LkObjPayload.atPtr at hmEA; simp only [hmdA, ↓reduceIte] at hmEA
                sym => fsteps; tactic => exact ⟨hmsEq, rfl⟩)
          dsimp only at hnu0; subst nu0; subst m0
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (fun p m0 => p.1 = BitVec.ofNat 64 nvVal ∧ m0 = m)
                (fun _ ⟨nv0, ⟨⟩⟩ m0 ⟨hnv0, hm0⟩ => ?_)
                (fun Jv hJv => by
                  by_cases hb : bVal ≤ lkMaxSmallNat
                  · obtain ⟨h1, hbOdd, _, _⟩ := hnvSc hb
                    sym => fsteps; tactic => exact ⟨by simp [h1], rfl⟩
                  · obtain ⟨hbEv, eB, maB, msB, mdB, lsB, lcB, hpayB, hmdB, hszB, hlenB, hmEB⟩ :=
                      hnvMpz (by omega)
                    have hmsEq : msB.setWidth 64 = BitVec.ofNat 64 nvVal :=
                      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth,
                        Nat.mod_eq_of_lt (by have := msB.isLt; omega), hszB, hlenB, hnvTo])
                    unfold LkHeapObj.atPtr at hmEB; rw [hpayB] at hmEB
                    unfold LkObjPayload.atPtr at hmEB; simp only [hmdB, ↓reduceIte] at hmEB
                    sym => fsteps; tactic => exact ⟨hmsEq, rfl⟩)
              dsimp only at hnv0; subst nv0; subst m0
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group (fun p m0 => p.1 = BitVec.ofNat 64 mVal ∧ m0 = m)
                    (fun _ ⟨m0v, ⟨⟩⟩ m0 ⟨hm0v, hm0⟩ => ?_)
                    (fun Jm hJm => by
                      by_cases hgt : nvVal < nuVal
                      · have hult : (BitVec.ofNat 64 nvVal).ult (BitVec.ofNat 64 nuVal) = true := by
                          unfold BitVec.ult; rw [hnuTo, hnvTo]; simp [hgt]
                        have hmax : mVal = nuVal := Nat.max_eq_left (by omega)
                        sym => fsteps; tactic => exact ⟨by simp [hmax], rfl⟩
                      · have hult :
                            (BitVec.ofNat 64 nvVal).ult (BitVec.ofNat 64 nuVal) = false := by
                          unfold BitVec.ult; rw [hnuTo, hnvTo]; simp [hgt]
                        have hmax : mVal = nvVal := Nat.max_eq_right (by omega)
                        sym => fsteps; tactic => exact ⟨by simp [hmax], rfl⟩)
                  dsimp only at hm0v; subst m0v; subst m0
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_call_spec hMalloc ?_
                      dsimp only [vals, Arg.val]
                      refine ⟨regs, live, lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R,
                        by framecalc using hm, ?_⟩
                      rintro up m1 (⟨rfl, _, hm1⟩ |
                        ⟨regs1, ucap, hgeom1, hupNe, hupMod, hucapGe, _, _, _, hucapFit, hupNone,
                          hm1⟩)
                      · sym =>
                          fsteps
                          ftactic =>
                            exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs,
                              sep_cast hm1 (by ac_rfl)⟩
                      · change (BitVec.ofNat 64 mVal <<< (3 : BitVec 64)).toNat ≤ ucap at hucapGe
                        rw [hshlM] at hucapGe
                        have hucapLe : ucap ≤ 2 ^ 64 := by omega
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine wp_call_spec hMalloc ?_
                            dsimp only [vals, Arg.val]
                            refine ⟨regs1, AllocMap.insert live up ucap,
                              region up ucap ⋆ lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R,
                              by framecalc using hm1, ?_⟩
                            rintro wp0 m2 (⟨rfl, _, hm2⟩ |
                              ⟨regs2, wcap, hgeom2, hwpNe, hwpMod, hwcapGe, _, _, _, hwcapFit,
                                hwpNone, hm2⟩)
                            · sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_call_spec hFree ?_
                                  dsimp only [vals, Arg.val]
                                  refine ⟨regs1, AllocMap.insert live up ucap,
                                    lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R, ?_⟩
                                  simp only [hupNe, ↓reduceIte]
                                  refine ⟨ucap, AllocMap.insert_self live up ucap,
                                    by framecalc using hm2, ?_⟩
                                  intro regs3 m3 hgeom3 hm3
                                  dsimp only [wp]
                                  rw [AllocMap.erase_insert_of_none hupNone] at hm3
                                  exact hQ 0#64 m3 (Or.inl ⟨rfl, regs3,
                                    sameRegionsGeom_trans hgeom1 hgeom3, sep_cast hm3 (by ac_rfl)⟩)
                            · have hwpNeUp : wp0 ≠ up := fun heq => by
                                subst heq; rw [AllocMap.insert_self] at hwpNone; nomatch hwpNone
                              have hwpNoneLive : live wp0 = none := by
                                rwa [AllocMap.insert_ne live hwpNeUp] at hwpNone
                              change ((3#64 * BitVec.ofNat 64 mVal) <<< (3 : BitVec 64)).toNat ≤
                                wcap at hwcapGe
                              rw [hshl3M] at hwcapGe
                              have hwcapLe : wcap ≤ 2 ^ 64 := by omega
                              obtain ⟨uXs0, huLen0, hm2a⟩ :=
                                region_split_array64 (p := up) (n := mVal) (cap := ucap)
                                  (R := region wp0 wcap ⋆
                                    MultiHeapInv rt regs2
                                      (AllocMap.insert (AllocMap.insert live up ucap) wp0 wcap) ⋆
                                    lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R)
                                  hucapGe hucapLe (sep_cast hm2 (by ac_rfl))
                              obtain ⟨wXs3, hwLen3, hm2b⟩ :=
                                region_split_array64 (p := wp0) (n := 3 * mVal) (cap := wcap)
                                  (R := array64 up uXs0 ⋆
                                    region (up + BitVec.ofNat 64 (mVal * 8)) (ucap - mVal * 8) ⋆
                                    MultiHeapInv rt regs2
                                      (AllocMap.insert (AllocMap.insert live up ucap) wp0 wcap) ⋆
                                    lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R)
                                  hwcapGe hwcapLe (sep_cast hm2a (by ac_rfl))
                              clear hm2 hm2a hm1
                              let wXs0 := wXs3.take mVal
                              let qXs0 := (wXs3.drop mVal).take mVal
                              let rXs0 := wXs3.drop (mVal + mVal)
                              have hwL0 : wXs0.length = mVal := by
                                dsimp only [wXs0]; rw [List.length_take_of_le (by omega)]
                              have hqL0 : qXs0.length = mVal := by
                                dsimp only [qXs0]
                                rw [List.length_take_of_le (by simp [hwLen3]; omega)]
                              have hrL0 : rXs0.length = mVal := by
                                dsimp only [rXs0]; rw [List.length_drop, hwLen3]; omega
                              let qp := wp0 + BitVec.ofNat 64 (mVal * 8)
                              let rp := qp + BitVec.ofNat 64 (mVal * 8)
                              let FrameRest : Mem 64 → Prop :=
                                region (up + BitVec.ofNat 64 (mVal * 8)) (ucap - mVal * 8) ⋆
                                region (wp0 + BitVec.ofNat 64 ((3 * mVal) * 8))
                                  (wcap - (3 * mVal) * 8) ⋆
                                MultiHeapInv rt regs2
                                  (AllocMap.insert (AllocMap.insert live up ucap) wp0 wcap) ⋆
                                lkRtMetaMem rt rm ⋆ R
                              let FrameBase : Mem 64 → Prop :=
                                FrameRest ⋆ LkNatPairMem a b aVal bVal
                              have hm2c : (array64 up uXs0 ⋆ array64 wp0 wXs0 ⋆ array64 qp qXs0 ⋆
                                  array64 rp rXs0 ⋆ FrameBase) m2 := by
                                have hsp : wXs3 = wXs0 ++ (qXs0 ++ rXs0) := by
                                  dsimp only [wXs0, qXs0, rXs0]
                                  rw [← List.drop_drop, List.take_append_drop,
                                    List.take_append_drop]
                                rw [hsp, array64_append, array64_append, hwL0, hqL0,
                                  show BitVec.ofNat 64 (8 * mVal) = BitVec.ofNat 64 (mVal * 8) by
                                    rw [Nat.mul_comm]] at hm2b
                                dsimp only [qp, rp, FrameBase, FrameRest]; framecalc using hm2b
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_join_group
                                    (fun _ m3 => ∃ uXs1 : List (BitVec 64), uXs1.length = mVal ∧
                                      limbsVal (uXs1.take nuVal) = aVal ∧
                                      (array64 up uXs1 ⋆ array64 wp0 wXs0 ⋆ array64 qp qXs0 ⋆
                                       array64 rp rXs0 ⋆ FrameBase) m3)
                                    (fun _ _ m3 ⟨uXs1, huL1, huVal1, hm3⟩ => ?_)
                                    (fun Ji hJi => ?_)
                                  · sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        refine wp_join_group
                                          (fun _ m4 => ∃ wXs1 : List (BitVec 64),
                                            wXs1.length = mVal ∧
                                            limbsVal (wXs1.take nvVal) = bVal ∧
                                            wXs1[nvVal - 1]! ≠ 0#64 ∧
                                            (array64 up uXs1 ⋆ array64 wp0 wXs1 ⋆ array64 qp qXs0 ⋆
                                             array64 rp rXs0 ⋆ FrameBase) m4)
                                          (fun _ _ m4 ⟨wXs1, hwL1, hwVal1, hwTop1, hm4⟩ => ?_)
                                          (fun Jj hJj => ?_)
                                        · sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              exact lk_gcd_while_wp hFree hCopy hDivMod hTrim
                                                hFinish
                                                (sameRegionsGeom_trans hgeom1 hgeom2)
                                                (by rw [hmShlNat]) (by rw [hmShlNat])
                                                hupNe hupMod hupNone hwpNe hwpNeUp hwpNoneLive hmMax
                                                (by rw [hnuTo]; exact hnuPos)
                                                (by rw [hnuTo]; exact Nat.le_max_left _ _)
                                                (by rw [hnvTo]; exact Nat.le_max_right _ _)
                                                huL1 hwL1 hqL0 hrL0
                                                (fun _ => by rw [hnvTo]; exact hwTop1)
                                                (by rw [hnuTo, hnvTo, huVal1, hwVal1])
                                                hucapGe hucapLe hwcapGe hwcapLe
                                                (by dsimp only [FrameBase, FrameRest, qp, rp] at hm4
                                                    framecalc using hm4)
                                                hQ
                                        · by_cases hb : bVal ≤ lkMaxSmallNat
                                          · obtain ⟨hnv1, hbOdd, hshB, hubNe0⟩ := hnvSc hb
                                            rcases wXs0 with _ | ⟨w0, wTail⟩
                                            · simp at hwL0; omega
                                            · rw [array64_cons] at hm3
                                              sym =>
                                                fsteps
                                                ftactic =>
                                                  rename_i m4 hm4
                                                  refine ⟨(b >>> 1) :: wTail, by simpa using hwL0,
                                                    by rw [hnv1]; simp only [List.take_succ_cons,
                                                         List.take_zero, limbsVal_singleton]
                                                       exact hshB,
                                                    by rw [hnv1]
                                                       simpa [BitVec.ushiftRight_eq'] using hubNe0,
                                                    ?_⟩
                                                  rw [array64_cons]; framecalc using hm4
                                          · obtain ⟨hbEv, _⟩ := hnvMpz (by omega)
                                            let RB : Mem 64 → Prop :=
                                              array64 up uXs1 ⋆ array64 wp0 wXs0 ⋆
                                              array64 qp qXs0 ⋆ array64 rp rXs0 ⋆ FrameRest
                                            have hmB3 : (LkNatMem b bVal ⋆ array64 wp0 wXs0 ⋆
                                                (LkNatMem a aVal ⋆ array64 up uXs1 ⋆
                                                 array64 qp qXs0 ⋆ array64 rp rXs0 ⋆
                                                 FrameRest)) m3 := by
                                              dsimp only [FrameBase] at hm3
                                              rcases sep_or_l.mp (sep_cast hm3
                                                  (by dsimp only [RB]; ac_rfl) :
                                                  (LkNatPairMem a b aVal bVal ⋆ RB) m3)
                                                with hAl | hDj
                                              · rw [sep_pure_l, sep_pure_l] at hAl
                                                exact absurd hAl.2.1 hneAB
                                              · dsimp only [RB] at hDj
                                                exact sep_cast hDj (by ac_rfl)
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                refine lk_gcd_copy_mpz_wp hCopy
                                                  (Nat.lt_of_not_ge hb) hnvPos
                                                  (Nat.le_max_right _ _) hmMax hwL0 hnvEq hmB3
                                                  fun wXs1 m4 hwL1 hwVal1 hwTop1 hm4 => hJj () m4
                                                    ⟨wXs1, hwL1, hwVal1, hwTop1, ?_⟩
                                                let RB' : Mem 64 → Prop :=
                                                  array64 up uXs1 ⋆ array64 wp0 wXs1 ⋆
                                                  array64 qp qXs0 ⋆ array64 rp rXs0 ⋆ FrameRest
                                                have hP : (LkNatPairMem a b aVal bVal ⋆ RB') m4 :=
                                                  sep_mono (P := LkNatMem a aVal ⋆ LkNatMem b bVal)
                                                    (P' := LkNatPairMem a b aVal bVal)
                                                    (fun _ h => Or.inr h)
                                                    (sep_cast hm4 (by dsimp only [RB']; ac_rfl) :
                                                      ((LkNatMem a aVal ⋆ LkNatMem b bVal) ⋆
                                                       RB') m4)
                                                dsimp only [FrameBase, RB'] at hP ⊢
                                                framecalc using hP
                                  · by_cases ha : aVal ≤ lkMaxSmallNat
                                    · obtain ⟨hnu1, haOdd, hshA, _⟩ := hnuSc ha
                                      rcases uXs0 with _ | ⟨u0, uTail⟩
                                      · simp at huLen0; omega
                                      · rw [array64_cons] at hm2c
                                        sym =>
                                          fsteps
                                          ftactic =>
                                            rename_i m3 hm3
                                            refine ⟨(a >>> 1) :: uTail, by simpa using huLen0,
                                              by rw [hnu1]; simp only [List.take_succ_cons,
                                                   List.take_zero, limbsVal_singleton]
                                                 exact hshA, ?_⟩
                                            rw [array64_cons]; framecalc using hm3
                                    · obtain ⟨haEv, _⟩ := hnuMpz (by omega)
                                      let RA : Mem 64 → Prop :=
                                        array64 up uXs0 ⋆ array64 wp0 wXs0 ⋆
                                        array64 qp qXs0 ⋆ array64 rp rXs0 ⋆ FrameRest
                                      have hmA2 : (LkNatMem a aVal ⋆ array64 up uXs0 ⋆
                                          (LkNatMem b bVal ⋆ array64 wp0 wXs0 ⋆
                                           array64 qp qXs0 ⋆ array64 rp rXs0 ⋆
                                           FrameRest)) m2 := by
                                        dsimp only [FrameBase] at hm2c
                                        rcases sep_or_l.mp (sep_cast hm2c
                                            (by dsimp only [RA]; ac_rfl) :
                                            (LkNatPairMem a b aVal bVal ⋆ RA) m2) with hAl | hDj
                                        · rw [sep_pure_l, sep_pure_l] at hAl
                                          exact absurd hAl.2.1 hneAB
                                        · dsimp only [RA] at hDj; exact sep_cast hDj (by ac_rfl)
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          refine lk_gcd_copy_mpz_wp hCopy (Nat.lt_of_not_ge ha)
                                            hnuPos (Nat.le_max_left _ _) hmMax huLen0 hnuEq hmA2
                                            fun uXs1 m3 huL1 huVal1 _ hm3 => hJi () m3
                                              ⟨uXs1, huL1, huVal1, ?_⟩
                                          let RA' : Mem 64 → Prop :=
                                            array64 up uXs1 ⋆ array64 wp0 wXs0 ⋆
                                            array64 qp qXs0 ⋆ array64 rp rXs0 ⋆ FrameRest
                                          have hP : (LkNatPairMem a b aVal bVal ⋆ RA') m3 :=
                                            sep_mono (P := LkNatMem a aVal ⋆ LkNatMem b bVal)
                                              (P' := LkNatPairMem a b aVal bVal)
                                              (fun _ h => Or.inr h)
                                              (sep_cast hm3 (by dsimp only [RA']; ac_rfl) :
                                                ((LkNatMem a aVal ⋆ LkNatMem b bVal) ⋆ RA') m3)
                                          dsimp only [FrameBase, RA'] at hP ⊢; framecalc using hP

public section

theorem lk_nat_gcd_wp (Γ : Env)
    (hAllocLimbs : Γ.Has "lk_alloc_mpz_limbs" lkAllocMpzLimbsSpecG)
    (hBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec)
    (hDivMod : Γ.Has "bn_divmod" bnDivModSpec)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec) :
    ∀ xs m Q X, lkNatGcdSpec xs m Q X → Func.wp Γ lk_nat_gcd.body xs m Q X := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, bVal, R, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_gcd, lk_nat_gcd_body]
  obtain ⟨ha1, hb1, haScP, hbScP, haMpzP, hbMpzP⟩ :=
    lkNatPairMem_a_props (sep_cast hm (by ac_rfl) :
      (LkNatPairMem a b aVal bVal ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
  by_cases ha0 : aVal = 0
  · have haEq1 : a = 1#64 := ha1.mpr ha0
    have hgcdB : Nat.gcd aVal bVal = bVal := by rw [ha0, Nat.gcd_zero_left]
    by_cases hb : bVal ≤ lkMaxSmallNat
    · have ⟨hbSc, _⟩ := hbScP hb
      have hbOdd : (b &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hbSc
      have hbEq : b = lkBox (BitVec.ofNat 64 bVal) := by
        rcases sep_or_l.mp (sep_cast hm (by ac_rfl) :
            (LkNatPairMem a b aVal bVal ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
          with hAl | hDj
        · rw [sep_pure_l, sep_pure_l] at hAl; rw [← hAl.1, ← hAl.2.1]
          exact (lkNatMem_scalar_props (by omega) hAl.2.2).1
        · exact (lkNatMem_scalar_props (R := LkNatMem a aVal ⋆ MultiHeapInv rt regs live ⋆
            lkRtMetaMem rt rm ⋆ R) hb (sep_cast hDj (by ac_rfl))).1
      sym =>
        fsteps
        ftactic =>
          refine Or.inr ?_
          unfold LkNatOut; simp only [hgcdB, hb, ↓reduceIte]
          exact ⟨hbEq, regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
    · have hbGt : lkMaxSmallNat < bVal := by omega
      have hDisj : ((LkNatMem a aVal ⋆ LkNatMem b bVal) ⋆
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m := by
        rcases sep_or_l.mp (sep_cast hm (by ac_rfl) :
            (LkNatPairMem a b aVal bVal ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
          with hAl | hDj
        · rw [sep_pure_l, sep_pure_l] at hAl; omega
        · exact hDj
      obtain ⟨eB, maB, msB, mdB, lsB, lcB, hbSc, hpayB, hwfB, hmdB, hszB, hlenMaxB, hposB, htopB,
        hvalB, hmB⟩ := lkNatMem_mpz_props hbGt (sep_cast hDisj (by ac_rfl) :
          (LkNatMem b bVal ⋆ (LkNatMem a aVal ⋆ MultiHeapInv rt regs live ⋆
            lkRtMetaMem rt rm ⋆ R)) m)
      have hbEv : (b &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar hbSc
      have hmB_raw := hmB
      unfold LkHeapObj.atPtr at hmB; rw [hpayB] at hmB
      unfold LkObjPayload.atPtr at hmB; simp only [hmdB, ↓reduceIte] at hmB
      sym =>
        fsteps_nogrp
        ftactic =>
          refine lk_alloc_mpz_copy_call_wp hAllocLimbs hbGt hbSc hpayB hwfB hmdB hszB hlenMaxB
            hposB htopB hvalB (by framecalc using hmB_raw) (fun p m' hout => ?_)
          refine hQ p m' (Or.inr ?_)
          rw [hgcdB]
          exact lkNatOut_mono (fun m0 h0 =>
            sep_mono (P := LkNatMem a aVal ⋆ LkNatMem b bVal) (fun _ h => Or.inr h)
              (sep_cast h0 (by ac_rfl))) hout
  · have haNe1 : a ≠ 1#64 := fun h => ha0 (ha1.mp h)
    have haPos : 0 < aVal := Nat.pos_of_ne_zero ha0
    by_cases hb0 : bVal = 0
    · have hbEq1 : b = 1#64 := hb1.mpr hb0
      have hgcdA : Nat.gcd aVal bVal = aVal := by rw [hb0, Nat.gcd_zero_right]
      by_cases ha : aVal ≤ lkMaxSmallNat
      · have ⟨haSc, _⟩ := haScP ha
        have haOdd : (a &&& 1#64) ≠ 0#64 := bne_iff_ne.mp haSc
        have haEq : a = lkBox (BitVec.ofNat 64 aVal) := by
          rcases sep_or_l.mp (sep_cast hm (by ac_rfl) :
              (LkNatPairMem a b aVal bVal ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
            with hAl | hDj
          · rw [sep_pure_l, sep_pure_l] at hAl; omega
          · exact (lkNatMem_scalar_props (R := LkNatMem b bVal ⋆ MultiHeapInv rt regs live ⋆
              lkRtMetaMem rt rm ⋆ R) ha (sep_cast hDj (by ac_rfl))).1
        sym =>
          fsteps
          ftactic =>
            refine Or.inr ?_
            unfold LkNatOut; simp only [hgcdA, ha, ↓reduceIte]
            exact ⟨haEq, regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
      · have haGt : lkMaxSmallNat < aVal := by omega
        have hDisj : ((LkNatMem a aVal ⋆ LkNatMem b bVal) ⋆
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m := by
          rcases sep_or_l.mp (sep_cast hm (by ac_rfl) :
              (LkNatPairMem a b aVal bVal ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
            with hAl | hDj
          · rw [sep_pure_l, sep_pure_l] at hAl; omega
          · exact hDj
        obtain ⟨eA, maA, msA, mdA, lsA, lcA, haSc, hpayA, hwfA, hmdA, hszA, hlenMaxA, hposA, htopA,
          hvalA, hmA⟩ := lkNatMem_mpz_props haGt (sep_cast hDisj (by ac_rfl) :
            (LkNatMem a aVal ⋆ (LkNatMem b bVal ⋆ MultiHeapInv rt regs live ⋆
              lkRtMetaMem rt rm ⋆ R)) m)
        have haEv : (a &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar haSc
        have hmA_raw := hmA
        unfold LkHeapObj.atPtr at hmA; rw [hpayA] at hmA
        unfold LkObjPayload.atPtr at hmA; simp only [hmdA, ↓reduceIte] at hmA
        sym =>
          fsteps_nogrp
          ftactic =>
            refine lk_alloc_mpz_copy_call_wp hAllocLimbs haGt haSc hpayA hwfA hmdA hszA hlenMaxA
              hposA htopA hvalA (by framecalc using hmA_raw) (fun p m' hout => ?_)
            refine hQ p m' (Or.inr ?_)
            rw [hgcdA]
            exact lkNatOut_mono (fun m0 h0 =>
              sep_mono (P := LkNatMem a aVal ⋆ LkNatMem b bVal) (fun _ h => Or.inr h)
                (sep_cast h0 (by ac_rfl))) hout
    · have hbNe1 : b ≠ 1#64 := fun h => hb0 (hb1.mp h)
      have hbPos : 0 < bVal := Nat.pos_of_ne_zero hb0
      by_cases hbothSc : aVal ≤ lkMaxSmallNat ∧ bVal ≤ lkMaxSmallNat
      · obtain ⟨ha, hb⟩ := hbothSc
        have ⟨haSc, haU⟩ := haScP ha; have ⟨hbSc, hbU⟩ := hbScP hb
        have handNe0 : ((a &&& b) &&& 1#64) ≠ 0#64 := and_and_one_ne0 haSc hbSc
        have hshA : (a >>> (1 : BitVec 64)).toNat = aVal := bv64_shr1_toNat haU
        have hshB : (b >>> (1 : BitVec 64)).toNat = bVal := bv64_shr1_toNat hbU
        sym =>
          fsteps_nogrp
          ftactic =>
            refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
              (fun st => (st.1, st.2, ())) (fun st => st.2.toNat)
              (fun st => st.1.toNat ≤ lkMaxSmallNat ∧ st.2.toNat ≤ lkMaxSmallNat ∧
                Nat.gcd st.1.toNat st.2.toNat = Nat.gcd aVal bVal)
              (fun _ => emp) (fun m' => m' = m)
              (fun _L hL => by
                dsimp only [wp, vals, Arg.val]
                exact hL (a >>> 1, b >>> 1) m
                  ⟨by rw [show (a >>> 1).toNat = aVal from haU]; exact ha,
                   by rw [show (b >>> 1).toNat = bVal from hbU]; exact hb,
                   by rw [show (a >>> 1).toNat = aVal from haU,
                        show (b >>> 1).toNat = bVal from hbU]⟩
                  (by rw [emp_sep]))
              fun _L ⟨u, v⟩ mL ⟨huLe, hvLe, hgcdL⟩ hmL ih => ?_
            rw [emp_sep] at hmL; subst mL; dsimp only [Blocks.get] at huLe hvLe hgcdL ⊢
            by_cases hv0 : v = 0#64
            · have hgcdU : Nat.gcd aVal bVal = u.toNat := by
                rw [← hgcdL, hv0]; simp
              sym =>
                fsteps
                ftactic =>
                  refine Or.inr ?_
                  unfold LkNatOut; simp only [hgcdU, huLe, ↓reduceIte]
                  exact ⟨by change (u <<< (1 : BitVec 64)) ||| (1 : BitVec 64) = _
                            rw [BitVec.ofNat_toNat]; exact lkBox_eq_shl1 u,
                    regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
            · have hvPos : 0 < v.toNat := bv64_toNat_pos_of_ne hv0
              sym =>
                fsteps
                ftactic =>
                  refine ih (v, u % v) m
                    (by dsimp only; rw [BitVec.toNat_umod]; exact Nat.mod_lt _ hvPos)
                    ⟨hvLe, by rw [BitVec.toNat_umod]
                              exact Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ hvPos)) hvLe,
                     by rw [BitVec.toNat_umod, nat_gcd_mod_step, hgcdL]⟩
                    (by rw [emp_sep])
      · have handEq0 : ((a &&& b) &&& 1#64) = 0#64 := by
          by_cases ha : aVal ≤ lkMaxSmallNat
          · exact and_and_one_eq0_right (hbMpzP (by omega))
          · exact and_and_one_eq0_left (haMpzP (by omega))
        by_cases heq : aVal = bVal
        · have haGt : lkMaxSmallNat < aVal := by omega
          have hgcdA : Nat.gcd aVal bVal = aVal := by rw [heq, Nat.gcd_self]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_call_spec hBeq ?_
              dsimp only [vals, Arg.val]
              refine ⟨aVal, bVal, MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R,
                by framecalc using hm, ?_⟩
              simp only [heq, ↓reduceIte]
              rcases sep_or_l.mp (sep_cast hm (by ac_rfl) :
                  (LkNatPairMem a b aVal bVal ⋆
                   (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
                with hAl | hDj
              · rw [sep_pure_l, sep_pure_l] at hAl
                obtain ⟨hab, _, hmA0⟩ := hAl; subst hab
                obtain ⟨eA, maA, msA, mdA, lsA, lcA, haSc, hpayA, hwfA, hmdA, hszA, hlenMaxA,
                  hposA, htopA, hvalA, hmA⟩ := lkNatMem_mpz_props haGt hmA0
                have hmA_raw := hmA
                unfold LkHeapObj.atPtr at hmA; rw [hpayA] at hmA
                unfold LkObjPayload.atPtr at hmA; simp only [hmdA, ↓reduceIte] at hmA
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine lk_alloc_mpz_copy_call_wp hAllocLimbs haGt haSc hpayA hwfA hmdA hszA
                      hlenMaxA hposA htopA hvalA (by framecalc using hmA_raw) (fun p m' hout => ?_)
                    refine hQ p m' (Or.inr ?_)
                    rw [hgcdA]
                    exact lkNatOut_mono (fun m0 h0 =>
                      sep_mono (P := LkNatMem a aVal) (fun _ h => Or.inl ⟨rfl, heq, h⟩) h0) hout
              · obtain ⟨eA, maA, msA, mdA, lsA, lcA, haSc, hpayA, hwfA, hmdA, hszA, hlenMaxA,
                  hposA, htopA, hvalA, hmA⟩ := lkNatMem_mpz_props haGt
                    (sep_cast hDj (by ac_rfl) :
                      (LkNatMem a aVal ⋆ (LkNatMem b bVal ⋆ MultiHeapInv rt regs live ⋆
                        lkRtMetaMem rt rm ⋆ R)) m)
                have hmA_raw := hmA
                unfold LkHeapObj.atPtr at hmA; rw [hpayA] at hmA
                unfold LkObjPayload.atPtr at hmA; simp only [hmdA, ↓reduceIte] at hmA
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine lk_alloc_mpz_copy_call_wp hAllocLimbs haGt haSc hpayA hwfA hmdA hszA
                      hlenMaxA hposA htopA hvalA (by framecalc using hmA_raw) (fun p m' hout => ?_)
                    refine hQ p m' (Or.inr ?_)
                    rw [hgcdA]
                    exact lkNatOut_mono (fun m0 h0 =>
                      sep_mono (P := LkNatMem a aVal ⋆ LkNatMem b bVal) (fun _ h => Or.inr h)
                        (sep_cast h0 (by ac_rfl))) hout
        · exact lk_nat_gcd_slow_wp Γ hBeq hMalloc hFree hCopy hDivMod hTrim hFinish rt pool a b
            m Q X regs live rm aVal bVal R haPos hbPos heq haNe1 hbNe1 handEq0 hm hQ

end

end LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridgeGcdPow
