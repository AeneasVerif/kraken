/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
public import LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum.bn_mul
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
# FrameCalc WP Soundness Proofs for Direct Raw-Limb `LkMpz` Part 2 (`ProofsMpzBridge2.lean`)

`Γ`-parametric FrameCalc WP soundness proofs (`framecalc.check true`, `<= std3`, `0` `sorry`) for
`7` arithmetic, conversion, size, and exponentiation functions in `Runtime/MpzBridge.lean`
(companion `ProofsMpzBridgeGcdPow.lean` certifies `lk_nat_divmod`, `lk_nat_div`, `lk_nat_mod`,
and `lk_nat_gcd`), reusing `bn_trim`, `bn_copy`, `bn_sub`, and `bn_mul` (`bnMulSpec` + aliased
`bnMulSqrSpec`) directly from `LeanLCNF.Runtime.Spec.BigNum`:
- `lk_alloc_mpz_limbs`, `lk_nat_to_u64_mod`, `lk_nat_size_in_bytes`, `lk_nat_lt`
- `lk_nat_sub`, `lk_nat_mul` (disjoint + aliased squaring), `lk_nat_pow` (zero-leak iterative
  binary exponentiation over `LkTwoZoneInv` using `lk_dec`).
-/

set_option autoImplicit false
set_option Elab.async false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.C0Grind LeanQbe.T.Rep
open LeanQbe.T.LeanLCNF
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.LeanLCNF.Runtime.Ref LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Shared Arithmetic, Region, & `LkNatMem` Helpers -/

public section

theorem wp_call_spec {Γ : Env} {fn : String} {as bs rs : List Ty}
    {S : Spec as bs} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost} (hHas : Γ.Has fn S)
    (hPre : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call fn args k) m := wp_call_of_spec args k (hHas _ m _ X hPre)

theorem and_one_eq_zero_of_not_scalar {o : BitVec 64} (h : isTaggedScalar o = false) :
    (o &&& 1#64) = 0#64 := by unfold isTaggedScalar at h; simpa [bne] using h

theorem lkBox_eq_shl1 (x : BitVec 64) : (x <<< (1 : BitVec 64)) ||| (1 : BitVec 64) = lkBox x := by
  unfold lkBox; rw [BitVec.shiftLeft_eq']; rfl

theorem bv64_shr1_toNat {o : BitVec 64} {n : Nat} (h : (lkUnbox o).toNat = n) :
    (o >>> (1 : BitVec 64)).toNat = n := by simpa [lkUnbox, BitVec.ushiftRight_eq'] using h

theorem isTaggedScalar_of_mod16 {p : BitVec 64} (h : p.toNat % 16 = 0) :
    isTaggedScalar p = false := by
  have hand : p &&& 1#64 = 0#64 := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
    change p.toNat % 2 = 0; omega)
  simp [isTaggedScalar, hand]

theorem sameRegionsGeom_refl (regs : List RegionEntry) : SameRegionsGeom regs regs :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem sameRegionsGeom_trans {r1 r2 r3 : List RegionEntry}
    (h12 : SameRegionsGeom r1 r2) (h23 : SameRegionsGeom r2 r3) : SameRegionsGeom r1 r3 :=
  ⟨h23.1.trans h12.1, fun i hi1 hi3 =>
    let a := h12.2 i hi1 (h12.1.symm ▸ hi1); let b := h23.2 i (h12.1.symm ▸ hi1) hi3
    ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩⟩

theorem lkMkMpzHdr_toWord :
    lkMkMpzHdr.toWord = (1#64 ||| (24#64 <<< 32#64) ||| (250#64 <<< 56#64)) := by decide

theorem bv32_zext64_toNat {x : BitVec 32} {n : Nat} (hx : x.toNat = n) :
    (x.setWidth 64).toNat = n := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega), hx]

theorem bv64_shl3_toNat {x : BitVec 64} {n : Nat} (hx : x.toNat = n) (hlt : n * 8 < 2 ^ 64) :
    (x <<< (3 : BitVec 64)).toNat = n * 8 := by
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hx, show ((3 : BitVec 64)).toNat = 3 from rfl,
    Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl, Nat.mod_eq_of_lt hlt]

theorem bv64_shl3_eq {x : BitVec 64} {n : Nat} (hx : x.toNat = n) :
    (x <<< (3 : BitVec 64)) = BitVec.ofNat 64 (n * 8) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hx, show ((3 : BitVec 64)).toNat = 3 from rfl,
      Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl, BitVec.toNat_ofNat])

theorem list_set_last_split {xs : List (BitVec 64)} {k : Nat} {v : BitVec 64}
    (hlen : xs.length = k + 1) : xs.set k v = xs.take k ++ [v] := by
  apply List.ext_getElem (by simp [hlen]); intro j hj1 hj2
  by_cases hje : j = k
  · subst hje; rw [List.getElem_set_self, List.getElem_append_right
      (by rw [List.length_take_of_le (by omega)]; exact Nat.le_refl _)]
    simp [List.length_take_of_le (show j ≤ xs.length by omega)]
  · have hjlt : j < k := by simp [hlen] at hj1; omega
    rw [List.getElem_set_ne (Ne.symm hje), List.getElem_append_left
      (by rw [List.length_take_of_le (by omega)]; exact hjlt), List.getElem_take]

theorem region_split_mpz_hdr {p : BitVec 64} {cap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hge : 24 ≤ cap) (hfit : cap ≤ 2 ^ 64) (hm : (region p cap ⋆ R) m) :
    ∃ (w0 : BitVec 64) (w1 w2 : BitVec 32) (w3 : BitVec 64),
      (cell64 p w0 ⋆ cell (t := i32) (p + 8#64) w1 ⋆ cell (t := i32) (p + 12#64) w2 ⋆
       cell64 (p + 16#64) w3 ⋆ region (p + 24#64) (cap - 24) ⋆ R) m := by
  have h1 := region_split (a := p) (n1 := 8) (n2 := cap - 8) (by omega)
  have h2 := region_split (a := p + 8#64) (n1 := 4) (n2 := cap - 12) (by omega)
  have h3 := region_split (a := p + 12#64) (n1 := 4) (n2 := cap - 16) (by omega)
  have h4 := region_split (a := p + 16#64) (n1 := 8) (n2 := cap - 24) (by omega)
  rw [Nat.add_sub_of_le (by omega : 8 ≤ cap)] at h1
  rw [show 4 + (cap - 12) = cap - 8 by omega, show p + 8#64 + 4#64 = p + 12#64 by bv_omega] at h2
  rw [show 4 + (cap - 16) = cap - 12 by omega, show p + 12#64 + 4#64 = p + 16#64 by bv_omega] at h3
  rw [show 8 + (cap - 24) = cap - 16 by omega, show p + 16#64 + 8#64 = p + 24#64 by bv_omega] at h4
  rw [h1, h2, h3, h4] at hm
  have hc8 : ∀ {q : BitVec 64} {G : Mem 64 → Prop}, (region q 8 ⋆ G) m →
      ∃ w : BitVec 64, (cell64 q w ⋆ G) m := fun {q _} h =>
    sep_ex_l.mp (sep_mono (P := region q 8) (fun _ hf => region_to_cell_bits (b := 8) hf) h)
  have hc4 : ∀ {q : BitVec 64} {G : Mem 64 → Prop}, (region q 4 ⋆ G) m →
      ∃ w : BitVec 32, (cell (t := i32) q w ⋆ G) m := fun {q _} h =>
    sep_ex_l.mp (sep_mono (P := region q 4) (fun _ hf => region_to_cell_bits (b := 4) hf) h)
  obtain ⟨w0, hm0⟩ := hc8 (sep_cast hm (by ac_rfl) : (region p 8 ⋆ (region (p + 8#64) 4 ⋆
    region (p + 12#64) 4 ⋆ region (p + 16#64) 8 ⋆ region (p + 24#64) (cap - 24) ⋆ R)) m)
  obtain ⟨w1, hm1⟩ := hc4 (sep_cast hm0 (by ac_rfl) : (region (p + 8#64) 4 ⋆ (cell64 p w0 ⋆
    region (p + 12#64) 4 ⋆ region (p + 16#64) 8 ⋆ region (p + 24#64) (cap - 24) ⋆ R)) m)
  obtain ⟨w2, hm2⟩ := hc4 (sep_cast hm1 (by ac_rfl) : (region (p + 12#64) 4 ⋆ (cell64 p w0 ⋆
    cell (t := i32) (p + 8#64) w1 ⋆ region (p + 16#64) 8 ⋆ region (p + 24#64) (cap - 24) ⋆ R)) m)
  obtain ⟨w3, hm3⟩ := hc8 (sep_cast hm2 (by ac_rfl) : (region (p + 16#64) 8 ⋆ (cell64 p w0 ⋆
    cell (t := i32) (p + 8#64) w1 ⋆ cell (t := i32) (p + 12#64) w2 ⋆
    region (p + 24#64) (cap - 24) ⋆ R)) m)
  exact ⟨w0, w1, w2, w3, sep_cast hm3 (by ac_rfl)⟩

theorem region_split_array64 {p : BitVec 64} {n cap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hge : n * 8 ≤ cap) (hfit : cap ≤ 2 ^ 64) (hm : (region p cap ⋆ R) m) :
    ∃ xs : List (BitVec 64), xs.length = n ∧
      (array64 p xs ⋆ region (p + BitVec.ofNat 64 (n * 8)) (cap - n * 8) ⋆ R) m := by
  have h := region_split (a := p) (n1 := 8 * n) (n2 := cap - n * 8) (by omega)
  rw [show 8 * n + (cap - n * 8) = cap by omega, show 8 * n = n * 8 by omega] at h; rw [h] at hm
  have hm1 : ((fun f => ∃ xs : List (BitVec 64), xs.length = n ∧ array64 p xs f) ⋆
      (region (p + BitVec.ofNat 64 (n * 8)) (cap - n * 8) ⋆ R)) m :=
    sep_mono (P := region p (n * 8)) (fun _ hf => by
      obtain ⟨xs, hlen, hxs⟩ := region_to_array_bits (b := 8) p n (by omega)
        (by simpa [Nat.mul_comm] using hf)
      exact ⟨xs, hlen, by rwa [← array64_eq_array] at hxs⟩) (sep_cast hm (by ac_rfl))
  obtain ⟨xs, hm1'⟩ := sep_ex_l.mp hm1; obtain ⟨hlen, hm2⟩ := sep_pure_l.mp hm1'
  exact ⟨xs, hlen, sep_cast hm2 (by ac_rfl)⟩

theorem array64_shrink_prefix {p : BitVec 64} {xs : List (BitVec 64)} {k cap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hle : k ≤ xs.length) (hge : xs.length * 8 ≤ cap)
    (hfit : cap ≤ 2 ^ 64)
    (hm : (array64 p xs ⋆ region (p + BitVec.ofNat 64 (xs.length * 8)) (cap - xs.length * 8) ⋆
      R) m) :
    (array64 p (xs.take k) ⋆ region (p + BitVec.ofNat 64 (k * 8)) (cap - k * 8) ⋆ R) m := by
  have htkLen : (xs.take k).length = k := List.length_take_of_le hle
  have hdpLen : (xs.drop k).length = xs.length - k := List.length_drop
  conv at hm => arg 1; arg 1; rw [← List.take_append_drop k xs, array64_append, htkLen]
  have hm2 : (region (p + BitVec.ofNat 64 (8 * k)) (8 * (xs.length - k)) ⋆
      (region (p + BitVec.ofNat 64 (xs.length * 8)) (cap - xs.length * 8) ⋆
       array64 p (xs.take k) ⋆ R)) m :=
    sep_mono (P := array64 (p + BitVec.ofNat 64 (8 * k)) (xs.drop k))
      (P' := region (p + BitVec.ofNat 64 (8 * k)) (8 * (xs.length - k)))
      (fun _ hf => hdpLen ▸ array64_to_region_len (xs.drop k) (by rw [hdpLen]; omega) hf)
      (sep_cast hm (by ac_rfl))
  have hmerge := region_split (a := p + BitVec.ofNat 64 (8 * k))
    (n1 := 8 * (xs.length - k)) (n2 := cap - xs.length * 8) (by omega)
  rw [show 8 * (xs.length - k) + (cap - xs.length * 8) = cap - k * 8 by omega, BitVec.add_assoc,
    ← BitVec.ofNat_add, show 8 * k + 8 * (xs.length - k) = xs.length * 8 by omega] at hmerge
  have hm3 : ((region (p + BitVec.ofNat 64 (8 * k)) (8 * (xs.length - k)) ⋆
      region (p + BitVec.ofNat 64 (xs.length * 8)) (cap - xs.length * 8)) ⋆
      (array64 p (xs.take k) ⋆ R)) m := sep_cast hm2 (by ac_rfl)
  rw [← hmerge, Nat.mul_comm 8 k] at hm3; exact sep_cast hm3 (by ac_rfl)

theorem limbLenNat_eq_of_nonzero_last {xs : List (BitVec 64)}
    (hpos : 0 < xs.length) (htop : xs[xs.length - 1]! ≠ 0#64) :
    xs.length = limbLenNat (limbsVal xs) := by
  have hne : xs ≠ [] := List.ne_nil_of_length_pos hpos
  have hlast : xs.getLast hne ≠ 0#64 := by
    rw [List.getLast_eq_getElem]; simpa [getElem!_pos xs (xs.length - 1) (by omega)] using htop
  have hge1 : 1 ≤ limbsVal xs :=
    Nat.le_trans Nat.one_le_two_pow (limbsVal_ge_pow_of_nonzero_last hne hlast)
  have hlog := limbsVal_log2 hne hlast
  have hclz : (xs.getLast hne).clz.toNat < 64 := by
    rw [BitVec.toNat_clz, ite_eq_right (fun h => hlast (BitVec.eq_of_toNat_eq (by simp [h])))]
    omega
  unfold limbLenNat; rw [ite_eq_right (by omega : ¬ limbsVal xs = 0), hlog]; omega

theorem limbLenNat_le_of_lt_pow {n k : Nat} (hlt : n < 2 ^ (64 * k)) : limbLenNat n ≤ k := by
  unfold limbLenNat; split
  · exact Nat.zero_le _
  · rename_i hne; have := (Nat.log2_lt hne).mpr hlt; omega

theorem limbLenNat_mul_le {a b na nb : Nat}
    (ha : a < 2 ^ (64 * na)) (hb : b < 2 ^ (64 * nb)) : limbLenNat (a * b) ≤ na + nb :=
  limbLenNat_le_of_lt_pow (by rw [Nat.mul_add, Nat.pow_add]; exact Nat.mul_lt_mul'' ha hb)

theorem sep_or_l {P1 P2 Q : Mem 64 → Prop} {m : Mem 64} :
    ((fun f => P1 f ∨ P2 f) ⋆ Q) m ↔ (P1 ⋆ Q) m ∨ (P2 ⋆ Q) m :=
  ⟨fun h => by rcases sep_iff.mp h with ⟨a, b, hu, hd, h1 | h2, hQ⟩
               · exact Or.inl (sep_iff.mpr ⟨a, b, hu, hd, h1, hQ⟩)
               · exact Or.inr (sep_iff.mpr ⟨a, b, hu, hd, h2, hQ⟩),
   fun h => by rcases h with h | h <;> rcases sep_iff.mp h with ⟨a, b, hu, hd, hp, hQ⟩
               · exact sep_iff.mpr ⟨a, b, hu, hd, Or.inl hp, hQ⟩
               · exact sep_iff.mpr ⟨a, b, hu, hd, Or.inr hp, hQ⟩⟩

theorem lkNatMem_scalar_props {o : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n ≤ lkMaxSmallNat) (hm : (LkNatMem o n ⋆ R) m) :
    o = lkBox (BitVec.ofNat 64 n) ∧ isTaggedScalar o = true ∧ (lkUnbox o).toNat = n ∧ R m := by
  unfold LkNatMem at hm; simp only [hle, ↓reduceIte] at hm; rw [sep_pure_l, emp_sep] at hm
  obtain ⟨rfl, hR⟩ := hm
  have hbv : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]
  exact ⟨rfl, isTaggedScalar_lkBox _,
    by rw [lkBox_unbox_small _ (by rw [hbv]; exact hle), hbv], hR⟩

theorem lkNatMem_mpz_props {o : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hgt : lkMaxSmallNat < n) (hm : (LkNatMem o n ⋆ R) m) :
    ∃ (e : LkHeapObj) (mpAlloc mpSize : BitVec 32) (mpD : BitVec 64)
      (limbs : List (BitVec 64)) (limbCap : Nat),
      isTaggedScalar o = false ∧ e.pay = .mpz mpAlloc mpSize mpD limbs limbCap ∧
      e.pay.Wf e.hdr e.cap ∧ mpD ≠ 0#64 ∧ mpSize.toNat = limbs.length ∧
      limbs.length < lkMaxMpzLimbs ∧ 0 < limbs.length ∧ limbs[limbs.length - 1]! ≠ 0#64 ∧
      limbsVal limbs = n ∧ (e.atPtr o ⋆ R) m := by
  unfold LkNatMem at hm; simp only [show ¬ n ≤ lkMaxSmallNat by omega, ↓reduceIte] at hm
  repeat (rw [sep_ex_l] at hm; obtain ⟨_, hm⟩ := hm)
  repeat rw [sep_pure_l] at hm
  exact ⟨_, _, _, _, _, _, hm⟩

theorem lkNatMem_of_mpz {o : BitVec 64} {n : Nat} {e : LkHeapObj}
    {mpAlloc mpSize : BitVec 32} {mpD : BitVec 64} {limbs : List (BitVec 64)} {limbCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hgt : lkMaxSmallNat < n) (hsc : isTaggedScalar o = false)
    (hpay : e.pay = .mpz mpAlloc mpSize mpD limbs limbCap) (hwf : e.pay.Wf e.hdr e.cap)
    (hmpD : mpD ≠ 0#64) (hsz : mpSize.toNat = limbs.length) (hlenMax : limbs.length < lkMaxMpzLimbs)
    (hpos : 0 < limbs.length) (htop : limbs[limbs.length - 1]! ≠ 0#64)
    (hval : limbsVal limbs = n) (hm : (e.atPtr o ⋆ R) m) : (LkNatMem o n ⋆ R) m := by
  unfold LkNatMem; simp only [show ¬ n ≤ lkMaxSmallNat by omega, ↓reduceIte]
  exact sep_mono (fun _ hf => ⟨e, mpAlloc, mpSize, mpD, limbs, limbCap, hsc, hpay, hwf, hmpD,
    hsz, hlenMax, hpos, htop, hval, hf⟩) hm

theorem lkNatPairMem_symm {a b : BitVec 64} {aVal bVal : Nat} {m : Mem 64}
    (h : LkNatPairMem a b aVal bVal m) : LkNatPairMem b a bVal aVal m :=
  h.elim (fun ⟨h1, h2, hm⟩ => Or.inl ⟨h1.symm, h2.symm, h1 ▸ h2 ▸ hm⟩)
    (fun hm => Or.inr (sep_cast hm (by ac_rfl)))

end

/-! ## 2. Public Specifications (`7` Functions + Combined `bnMulFullSpec`) -/

public section

/-- Combined `bn_mul` contract accepting both disjoint (`bnMulSpec`) and aliased squaring
(`bnMulSqrSpec`, `a = b ∧ na = nb`), enabling `Cert.lean` to wire `bn_mul` once for both paths. -/
@[expose] def bnMulFullSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun xs m Q X => bnMulSpec xs m Q X ∨ bnMulSqrSpec xs m Q X

theorem bnMulFullSpec_xfree : bnMulFullSpec.XFree := by
  intro xs m Q X1 X2 h
  rcases h with h1 | h2
  · exact Or.inl (bnMulSpec_xfree xs m Q X1 X2 h1)
  · rcases xs with ⟨a, na, b, nb, out, ⟨⟩⟩
    exact Or.inr h2

theorem bn_mul_full_wp (Γ : Env)
    (hZero : Γ.Has "bn_zero" bnZeroSpec) (hTrim : Γ.Has "bn_trim" bnTrimSpec) :
    ∀ xs m Q X, bnMulFullSpec xs m Q X → Func.wp Γ bn_mul_body xs m Q X := by
  rintro xs m Q X (h | h)
  · exact bn_mul_wp Γ hZero hTrim xs m Q X h
  · exact bn_mul_sqr_wp Γ hTrim xs m Q X h

/-- `LkNatOut` generalized to allow scratch-allocation OOM (`p = 0#64`, zero leaks, unchanged
`live`/`rm`) even when the mathematical result `resVal` fits in an inline scalar `≤ 2^63 - 1`. -/
@[expose] def LkNatOutOom (rt : BitVec 64) (regs : List RegionEntry) (live : AllocMap)
    (rm : LkRtMeta) (resVal : Nat) (p : BitVec 64) (F : Mem 64 → Prop) (m' : Mem 64) : Prop :=
  (p = 0#64 ∧
   ∃ regs', SameRegionsGeom regs regs' ∧
     (MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆ F) m') ∨
  LkNatOut rt regs live rm resVal p F m'

/-- Pure well-formedness of a read-only `LkObj` `Nat` view (`none` = inline scalar,
`some (mpSize, mpD, limbs)` = canonical `LkMpz` fields read by `lk_nat_mul`). -/
@[expose] def lkNatViewWf (o : BitVec 64) (n : Nat) :
    Option (BitVec 32 × BitVec 64 × List (BitVec 64)) → Prop
  | none => n ≤ lkMaxSmallNat ∧ o = lkBox (BitVec.ofNat 64 n)
  | some (ms, md, ls) =>
      lkMaxSmallNat < n ∧ isTaggedScalar o = false ∧ md ≠ 0#64 ∧
      ms.toNat = ls.length ∧ 0 < ls.length ∧ ls[ls.length - 1]! ≠ 0#64 ∧ limbsVal ls = n

/-- Exact read-only spatial footprint of a `LkObj` `Nat` view (leaving header, `mp_alloc`, and
capacity slack in the caller's frame so two-zone callers recover the exact `LkHeapObj`). -/
@[expose] def lkNatViewMem (o : BitVec 64) :
    Option (BitVec 32 × BitVec 64 × List (BitVec 64)) → Mem 64 → Prop
  | none => emp
  | some (ms, md, ls) => cell (t := i32) (o + 12#64) ms ⋆ cell64 (o + 16#64) md ⋆ array64 md ls

/-- Pair footprint over `lkNatViewMem`, supporting both aliased (`a = b`) and disjoint operands. -/
@[expose] def lkNatPairViewMem (a b : BitVec 64)
    (va vb : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) : Mem 64 → Prop :=
  fun m => (a = b ∧ va = vb ∧ lkNatViewMem a va m) ∨ (lkNatViewMem a va ⋆ lkNatViewMem b vb) m

/-- `lk_alloc_mpz_limbs(rt, src, nlimbs)`: trims `src[0..nlimbs-1]` and builds a canonical
`LkObj` `Nat` (returns `0#64` immediately if `nlimbs > lkMaxMpzLimbs`). -/
@[expose] def lkAllocMpzLimbsSpec : Spec [i64, i64, i64] [i64] :=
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

/-- `lk_nat_to_u64_mod(a) -> BitVec.ofNat 64 aVal` (`aVal % 2^64`). -/
@[expose] def lkNatToU64ModSpec : Spec [i64] [i64] :=
  fun (a, ()) m Q _ =>
    ∃ (aVal : Nat) (R : Mem 64 → Prop),
      (LkNatMem a aVal ⋆ R) m ∧ Q (BitVec.ofNat 64 aVal, ()) m

/-- Exact byte size reported by `lk_nat_size_in_bytes`: `8` for scalars, `limbLenNat n * 8` for
canonical `LkMpz`. -/
@[expose] def lkNatSizeInBytes (n : Nat) : BitVec 64 :=
  if n ≤ lkMaxSmallNat then 8#64 else BitVec.ofNat 64 (limbLenNat n * 8)

/-- `lk_nat_size_in_bytes(a) -> lkNatSizeInBytes aVal`. -/
@[expose] def lkNatSizeInBytesSpec : Spec [i64] [i64] :=
  fun (a, ()) m Q _ =>
    ∃ (aVal : Nat) (R : Mem 64 → Prop),
      (LkNatMem a aVal ⋆ R) m ∧ Q (lkNatSizeInBytes aVal, ()) m

/-- `lk_nat_lt(pool, a, b) -> (aVal < bVal ? 1 : 0)`. -/
@[expose] def lkNatLtSpec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, a, b, ()) m Q _ =>
    ∃ (aVal bVal : Nat) (R : Mem 64 → Prop),
      (LkNatPairMem a b aVal bVal ⋆ R) m ∧ Q (if aVal < bVal then 1#64 else 0#64, ()) m

/-- `lk_nat_sub(rt, pool, a, b) -> canonical LkObj(aVal - bVal)` (saturating Nat subtraction,
handles aliased `a = b`, zero-leak on scratch OOM). -/
@[expose] def lkNatSubSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (aVal bVal : Nat) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R) m ∧
      ∀ p m',
        LkNatOutOom rt regs live rm (aVal - bVal) p (LkNatPairMem a b aVal bVal ⋆ R) m' →
        Q (p, ()) m'

/-- `lk_nat_mul(rt, pool, a, b) -> canonical LkObj(aVal * bVal)` (supports both disjoint and
aliased `a = b` operands, preserves exact input `lkNatViewMem` fields without modifying caller
headers/slack, and guarantees `limbLenNat (aVal * bVal) ≤ lkMaxMpzLimbs` on non-null return). -/
@[expose] def lkNatMulSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (aVal bVal : Nat) (va vb : Option (BitVec 32 × BitVec 64 × List (BitVec 64)))
      (R : Mem 64 → Prop),
      lkNatViewWf a aVal va ∧ lkNatViewWf b bVal vb ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b va vb ⋆ R) m ∧
      ∀ p m',
        LkNatOut rt regs live rm (aVal * bVal) p (lkNatPairViewMem a b va vb ⋆ R) m' →
        (p ≠ 0#64 → limbLenNat (aVal * bVal) ≤ lkMaxMpzLimbs) →
        Q (p, ()) m'

/-- `lk_nat_pow(rt, pool, a, b) -> canonical LkObj(aVal ^ bVal)` over `LkTwoZoneInv`:
on OOM or exponent `> 2^32 - 1`, frees all temporary `LkMpz` intermediates via `lk_dec` with `0`
leaks and preserves `H_heap` verbatim; on success, returns boxed `lkBox (aVal ^ bVal)` or a single
fresh `LkMpz` inserted into `H_heap` denoting `aVal ^ bVal`. -/
@[expose] def lkNatPowSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (H_heap : LkHeapMap) (H_persist : LkPersistMap) (aVal bVal : Nat) (F : Mem 64 → Prop),
      LkNatDenotes H_heap a aVal ∧
      LkNatDenotes H_heap b bVal ∧
      (LkTwoZoneInv rt H_heap H_persist ⋆ F) m ∧
      ∀ p m',
        ((p = 0#64 ∧ (LkTwoZoneInv rt H_heap H_persist ⋆ F) m') ∨
         (if aVal ^ bVal ≤ lkMaxSmallNat then
            p = lkBox (BitVec.ofNat 64 (aVal ^ bVal)) ∧
            (LkTwoZoneInv rt H_heap H_persist ⋆ F) m'
          else
            ∃ eo : LkHeapObj,
              p ≠ 0#64 ∧ isTaggedScalar p = false ∧ H_heap p = none ∧ H_persist p = none ∧
              eo.hdr = lkMkMpzHdr ∧
              LkNatDenotes (H_heap.insert p eo) p (aVal ^ bVal) ∧
              (LkTwoZoneInv rt (H_heap.insert p eo) H_persist ⋆ F) m')) →
        Q (p, ()) m'

theorem lkAllocMpzLimbsSpec_xfree : lkAllocMpzLimbsSpec.XFree := by xfree
theorem lkNatToU64ModSpec_xfree : lkNatToU64ModSpec.XFree := by xfree
theorem lkNatSizeInBytesSpec_xfree : lkNatSizeInBytesSpec.XFree := by xfree
theorem lkNatLtSpec_xfree : lkNatLtSpec.XFree := by xfree
theorem lkNatSubSpec_xfree : lkNatSubSpec.XFree := by xfree
theorem lkNatMulSpec_xfree : lkNatMulSpec.XFree := by xfree
theorem lkNatPowSpec_xfree : lkNatPowSpec.XFree := by xfree

end

/-! ## 3. WP Proofs: `lk_alloc_mpz_limbs`, `to_u64_mod`, `size_in_bytes`, `lt`, `sub` -/

public section

theorem lk_alloc_mpz_limbs_wp (Γ : Env)
    (hTrim : Γ.Has "bn_trim" bnTrimSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hCopy : Γ.Has "bn_copy" bnCopySpec) :
    ∀ xs m Q X, lkAllocMpzLimbsSpec xs m Q X → Func.wp Γ lk_alloc_mpz_limbs.body xs m Q X := by
  rintro ⟨rt, src, nlimbs, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, lk_alloc_mpz_limbs, lk_alloc_mpz_limbs_body]
  unfold lkAllocMpzLimbsSpec at hspec
  by_cases hgtMax : lkMaxMpzLimbs < nlimbs.toNat
  · simp only [hgtMax, ↓reduceIte] at hspec
    have hgtBv : (0x0FFFFFFF#64 : BitVec 64).ult nlimbs = true := by
      unfold BitVec.ult; unfold lkMaxMpzLimbs at hgtMax; simp [hgtMax]
    sym => fsteps
  · simp only [hgtMax, ↓reduceIte] at hspec
    obtain ⟨regs, live, rm, srcXs, R, hnLe, hm, hQ⟩ := hspec
    have hleMax : nlimbs.toNat ≤ lkMaxMpzLimbs := by omega
    have hnotGtBv : (0x0FFFFFFF#64 : BitVec 64).ult nlimbs = false := by
      unfold BitVec.ult; unfold lkMaxMpzLimbs at hleMax
      simp [show ¬ 0x0FFFFFFF < nlimbs.toNat by omega]
    let resVal := limbsVal (srcXs.take nlimbs.toNat)
    let tn := trimLenLoop srcXs nlimbs.toNat
    have htnLeSrc : tn ≤ srcXs.length := Nat.le_trans (trimLenLoop_le srcXs nlimbs.toNat) hnLe
    have htnVal : limbsVal (srcXs.take tn) = resVal := limbsVal_trimLenLoop srcXs nlimbs.toNat hnLe
    have htnToNat : (BitVec.ofNat 64 tn).toNat = tn := by
      have := trimLenLoop_le srcXs nlimbs.toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hleMax; omega)]
    sym => fsteps_nogrp; ftactic =>
        refine wp_call_spec hTrim ?_; dsimp only [vals, Arg.val]
        refine ⟨srcXs, MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R, hnLe,
          by framecalc using hm, ?_⟩
        by_cases htn0 : tn = 0
        · have hres0 : resVal = 0 := by rw [← htnVal, htn0]; rfl
          have hle0 : limbsVal (srcXs.take nlimbs.toNat) ≤ lkMaxSmallNat := by
            change resVal ≤ lkMaxSmallNat; rw [hres0]; unfold lkMaxSmallNat; omega
          rw [show BitVec.ofNat 64 tn = 0#64 by simp [htn0]]
          sym => fsteps; ftactic =>
              unfold LkNatOut; simp only [hle0, ↓reduceIte]
              exact ⟨by change (1 : BitVec 64) = lkBox (BitVec.ofNat 64 resVal); rw [hres0]; decide,
                regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
        · have htnPos : 0 < tn := Nat.pos_of_ne_zero htn0
          have hbvNe0 : BitVec.ofNat 64 tn ≠ 0#64 := fun h => htn0 (by
            have := congrArg BitVec.toNat h; simpa [htnToNat] using this)
          have htopNz : srcXs[tn - 1]! ≠ 0#64 := trimLenLoop_nonzero srcXs nlimbs.toNat htnPos
          have hshl3 := bv64_shl3_toNat htnToNat (by
            have := trimLenLoop_le srcXs nlimbs.toNat; unfold lkMaxMpzLimbs at hleMax; omega)
          sym => fsteps_nogrp; ftactic =>
              change wp _ _ _ (.group _ _) _
              refine wp_join_group (fun _ m1 => m1 = m ∧ lkMaxSmallNat < resVal)
                (fun _ _ m1 ⟨hm1Eq, hgtSmall⟩ => ?_) (fun J1 hJ1 => ?_)
              · subst m1
                have hnotSmall : ¬ limbsVal (srcXs.take nlimbs.toNat) ≤ lkMaxSmallNat := by
                  change ¬ resVal ≤ lkMaxSmallNat; omega
                sym => fsteps_nogrp; ftactic =>
                    refine wp_call_spec hMalloc ?_; dsimp only [vals, Arg.val]
                    refine ⟨regs, live, lkRtMetaMem rt rm ⋆ array64 src srcXs ⋆ R,
                      by framecalc using hm, ?_⟩
                    rintro lp m1 (⟨rfl, _, hm1⟩ |
                      ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone,
                        hm1⟩)
                    · sym => fsteps; ftactic =>
                          unfold LkNatOut; simp only [hnotSmall, ↓reduceIte]
                          exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs,
                            sep_cast hm1 (by ac_rfl)⟩
                    · change (BitVec.ofNat 64 tn <<< (3 : BitVec 64)).toNat ≤ lcap at hlcapGe
                      rw [hshl3] at hlcapGe
                      sym => fsteps_nogrp; ftactic =>
                          refine wp_call_spec hMalloc ?_; dsimp only [vals, Arg.val]
                          refine ⟨regs1, AllocMap.insert live lp lcap,
                            region lp lcap ⋆ lkRtMetaMem rt rm ⋆ array64 src srcXs ⋆ R,
                            by framecalc using hm1, ?_⟩
                          rintro zp m2 (⟨rfl, _, hm2⟩ |
                            ⟨regs2, zcap, hgeom2, hzpNe, hzpMod, h24le, _, _, _, hzpFit, hzpNone,
                              hm2⟩)
                          · sym => fsteps_nogrp; ftactic =>
                                refine wp_call_spec hFree ?_; dsimp only [vals, Arg.val]
                                refine ⟨regs1, AllocMap.insert live lp lcap,
                                  lkRtMetaMem rt rm ⋆ array64 src srcXs ⋆ R, ?_⟩
                                simp only [hlpNe, ↓reduceIte]
                                refine ⟨lcap, AllocMap.insert_self live lp lcap,
                                  by framecalc using hm2, fun regs3 m3 hgeom3 hm3 => ?_⟩
                                dsimp only [wp]; rw [AllocMap.erase_insert_of_none hlpNone] at hm3
                                refine hQ 0#64 m3 (by
                                  unfold LkNatOut; simp only [hnotSmall, ↓reduceIte]
                                  exact Or.inl ⟨trivial, regs3,
                                    sameRegionsGeom_trans hgeom1 hgeom3, sep_cast hm3 (by ac_rfl)⟩)
                          · have hlpNeZp : lp ≠ zp := fun heq => by
                              subst heq; rw [AllocMap.insert_self] at hzpNone; nomatch hzpNone
                            have hzpNoneLive : live zp = none := by
                              rwa [AllocMap.insert_ne live (Ne.symm hlpNeZp)] at hzpNone
                            have hzpSc := isTaggedScalar_of_mod16 hzpMod
                            let Rlp := MultiHeapInv rt regs2
                                (AllocMap.insert (AllocMap.insert live lp lcap) zp zcap) ⋆
                              lkRtMetaMem rt rm ⋆ array64 src srcXs ⋆ R
                            obtain ⟨dstXs, hdstLen, hm2a⟩ := region_split_array64 (p := lp)
                              (n := tn) (cap := lcap) (R := region zp zcap ⋆ Rlp)
                              hlcapGe (by omega) (sep_cast hm2 (by dsimp only [Rlp]; ac_rfl))
                            clear hm2 hm1
                            sym => fsteps_nogrp; ftactic =>
                                refine wp_call_spec hCopy ?_; dsimp only [vals, Arg.val]
                                refine ⟨dstXs, srcXs, MultiHeapInv rt regs2
                                    (AllocMap.insert (AllocMap.insert live lp lcap) zp zcap) ⋆
                                  region zp zcap ⋆ region (lp + BitVec.ofNat 64 (tn * 8))
                                    (lcap - tn * 8) ⋆ lkRtMetaMem rt rm ⋆ R,
                                  by rw [htnToNat, hdstLen]; exact Nat.le_refl _,
                                  by rw [htnToNat]; exact htnLeSrc,
                                  by dsimp only [Rlp] at hm2a; framecalc using hm2a,
                                  fun m3 hm3 => ?_⟩
                                rw [htnToNat, List.drop_eq_nil_of_le (by omega), List.append_nil]
                                  at hm3
                                obtain ⟨zw0, zw1, zw2, zw3, hm3b⟩ := region_split_mpz_hdr (p := zp)
                                  (cap := zcap) (R := array64 lp (srcXs.take tn) ⋆
                                    region (lp + BitVec.ofNat 64 (tn * 8)) (lcap - tn * 8) ⋆ Rlp)
                                  h24le (by omega) (sep_cast hm3 (by dsimp only [Rlp]; ac_rfl))
                                clear hm3 hm2a
                                dsimp only [Rlp] at hm3b; unfold lkRtMetaMem at hm3b
                                have htkLen : (srcXs.take tn).length = tn :=
                                  List.length_take_of_le htnLeSrc
                                have htkTop :
                                    (srcXs.take tn)[(srcXs.take tn).length - 1]! ≠ 0#64 := by
                                  rw [htkLen, getElem!_pos (srcXs.take tn) (tn - 1)
                                      (by rw [htkLen]; omega), List.getElem_take]
                                  simpa [getElem!_pos srcXs (tn - 1) (by omega)] using htopNz
                                have hlimbLen : (srcXs.take tn).length = limbLenNat resVal :=
                                  htnVal ▸ limbLenNat_eq_of_nonzero_last (by rw [htkLen]; omega)
                                    htkTop
                                sym => fsteps; ftactic =>
                                    rename_i m4 hm4
                                    unfold LkNatOut; simp only [hnotSmall, ↓reduceIte]
                                    refine Or.inr ⟨regs2, lp, srcXs.take tn, lcap, zcap,
                                      sameRegionsGeom_trans hgeom1 hgeom2, hzpNe, hzpSc, hzpMod,
                                      hlpNe, hlpNeZp, hlpMod, hlimbLen, by rw [htkLen]; omega,
                                      htkTop, htnVal, by rw [htkLen]; omega, h24le, hlpNone,
                                      hzpNoneLive, ?_⟩
                                    unfold lkRtMetaMem LkHeapObj.atPtr LkObjPayload.atPtr
                                    rw [LeanObjHdr.bytesRep_atPtr_eq_cell64, lkMkMpzHdr_toWord]
                                    simp only [hlpNe, ↓reduceIte, htkLen]; framecalc using hm4
              · by_cases htn1 : tn = 1
                · have hbv1 : BitVec.ofNat 64 tn = 1#64 := by simp [htn1]
                  have h0Lt : 0 < srcXs.length := by omega
                  let v0 := srcXs[0]'h0Lt
                  have hvalV0 : resVal = v0.toNat := by
                    rw [← htnVal, htn1, list_take_succ_append h0Lt]; simp [v0]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hvLe : v0.toNat ≤ lkMaxSmallNat := by
                          dsimp only [v0]; unfold lkMaxSmallNat; c0_grind
                        unfold LkNatOut
                        simp only [show limbsVal (srcXs.take nlimbs.toNat) ≤ lkMaxSmallNat by
                          change resVal ≤ lkMaxSmallNat; omega, ↓reduceIte]
                        have hvEq : BitVec.ofNat 64 (limbsVal (srcXs.take nlimbs.toNat)) = v0 := by
                          change BitVec.ofNat 64 resVal = v0; rw [hvalV0]; simp
                        exact ⟨by rw [hvEq]; exact lkBox_eq_shl1 v0,
                          regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
                    · ftactic =>
                        have hvGt : lkMaxSmallNat < v0.toNat := by
                          dsimp only [v0]; unfold lkMaxSmallNat; c0_grind
                        exact ⟨rfl, by omega⟩
                · have hbvNe1 : BitVec.ofNat 64 tn ≠ 1#64 := fun h => htn1 (by
                    have := congrArg BitVec.toNat h; simpa [htnToNat] using this)
                  have htkLen : (srcXs.take tn).length = tn := List.length_take_of_le htnLeSrc
                  have htkNe : srcXs.take tn ≠ [] :=
                    List.ne_nil_of_length_pos (by rw [htkLen]; omega)
                  have htkLast : (srcXs.take tn).getLast htkNe ≠ 0#64 := by
                    have hge : (srcXs.take tn)[(srcXs.take tn).length - 1]'(by rw [htkLen]; omega) =
                        srcXs[tn - 1]'(by omega) := by simp [List.getElem_take, htkLen]
                    rw [List.getLast_eq_getElem, hge]
                    simpa [getElem!_pos srcXs (tn - 1) (by omega)] using htopNz
                  have hge64 : 2 ^ 64 ≤ resVal := by
                    rw [← htnVal]
                    have h1 := limbsVal_ge_pow_of_nonzero_last htkNe htkLast; rw [htkLen] at h1
                    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h1
                  sym => fsteps; ftactic => exact ⟨rfl, by unfold lkMaxSmallNat; omega⟩

theorem lk_nat_to_u64_mod_wp (Γ : Env) :
    ∀ xs m Q X, lkNatToU64ModSpec xs m Q X → Func.wp Γ lk_nat_to_u64_mod.body xs m Q X := by
  rintro ⟨a, ⟨⟩⟩ m Q X ⟨aVal, R, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_to_u64_mod, lk_nat_to_u64_mod_body]
  by_cases ha : aVal ≤ lkMaxSmallNat
  · obtain ⟨_, haSc, haUnbox, _⟩ := lkNatMem_scalar_props ha hm
    have haOdd : (a &&& 1#64) ≠ 0#64 := bne_iff_ne.mp haSc
    have hshrEq : a >>> (1 : BitVec 64) = BitVec.ofNat 64 aVal := BitVec.eq_of_toNat_eq (by
      rw [bv64_shr1_toNat haUnbox, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at ha; omega)])
    sym => fsteps; tactic => change Q (a >>> (1 : BitVec 64), ()) m; rw [hshrEq]; exact hQ
  · obtain ⟨e, ma, ms, md, ls, lc, haSc, hpay, _, hmd, hsz, _, hpos, _, hval, hmA⟩ :=
      lkNatMem_mpz_props (by omega) hm
    have haEv := and_one_eq_zero_of_not_scalar haSc
    have hmsNe0 : ms ≠ 0#32 := fun hz => by
      have := congrArg BitVec.toNat hz; rw [hsz] at this; change ls.length = 0 at this; omega
    unfold LkHeapObj.atPtr at hmA; rw [hpay] at hmA
    unfold LkObjPayload.atPtr at hmA; simp only [hmd, ↓reduceIte] at hmA
    rcases ls with _ | ⟨l0, ls'⟩
    · simp at hpos
    · have hmodEq : BitVec.ofNat 64 aVal = l0 := BitVec.eq_of_toNat_eq (by
        rw [← hval]; simp only [limbsVal]
        rw [BitVec.toNat_ofNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l0.isLt])
      rw [array64_cons] at hmA; sym => fsteps; tactic => rw [← hmodEq]; exact hQ

theorem lk_nat_size_in_bytes_wp (Γ : Env) :
    ∀ xs m Q X, lkNatSizeInBytesSpec xs m Q X → Func.wp Γ lk_nat_size_in_bytes.body xs m Q X := by
  rintro ⟨a, ⟨⟩⟩ m Q X ⟨aVal, R, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_size_in_bytes, lk_nat_size_in_bytes_body]
  by_cases ha : aVal ≤ lkMaxSmallNat
  · obtain ⟨_, haSc, _, _⟩ := lkNatMem_scalar_props ha hm
    have haOdd : (a &&& 1#64) ≠ 0#64 := bne_iff_ne.mp haSc
    unfold lkNatSizeInBytes at hQ; simp only [ha, ↓reduceIte] at hQ; sym => fsteps
  · obtain ⟨e, ma, ms, md, ls, lc, haSc, hpay, _, hmd, hsz, hlenMax, hpos, htop, hval, hmA⟩ :=
      lkNatMem_mpz_props (by omega) hm
    have haEv := and_one_eq_zero_of_not_scalar haSc
    have hnonNeg : ms.slt 0#32 = false := by
      rw [BitVec.slt, BitVec.toInt_eq_toNat_cond]
      simp [show 2 * ms.toNat < 2 ^ 32 by unfold lkMaxMpzLimbs at hlenMax; omega]
    have hlenEq : ls.length = limbLenNat aVal := hval ▸ limbLenNat_eq_of_nonzero_last hpos htop
    have hresEq : (ms.setWidth 64 <<< (3 : BitVec 64)) = lkNatSizeInBytes aVal := by
      unfold lkNatSizeInBytes; simp only [ha, ↓reduceIte]
      rw [bv64_shl3_eq (bv32_zext64_toNat hsz), hlenEq]
    unfold LkHeapObj.atPtr at hmA; rw [hpay] at hmA
    unfold LkObjPayload.atPtr at hmA; simp only [hmd, ↓reduceIte] at hmA
    sym =>
      fsteps
      tactic => change Q (ms.setWidth 64 <<< (3 : BitVec 64), ()) m; rw [hresEq]; exact hQ

theorem lk_nat_lt_wp (Γ : Env) (hBle : Γ.Has "lk_nat_ble" lkNatBleSpec) :
    ∀ xs m Q X, lkNatLtSpec xs m Q X → Func.wp Γ lk_nat_lt.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨aVal, bVal, R, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_lt, lk_nat_lt_body]
  refine wp_join_group (fun p m' => p.1 = (if aVal < bVal then 1#64 else 0#64) ∧ m' = m)
    (fun _ ⟨r, ⟨⟩⟩ m' ⟨hr, hm'⟩ => by
      dsimp only [Blocks.get, wp, vals, Arg.val] at hr ⊢; subst hr; subst hm'; exact hQ)
    (fun J hJ => ?_)
  refine wp_call_spec hBle ?_; dsimp only [vals, Arg.val]
  refine ⟨bVal, aVal, R, sep_mono (fun _ => lkNatPairMem_symm) hm, ?_⟩
  by_cases hle : bVal ≤ aVal
  · simp only [hle, ↓reduceIte]; have hnotLt : ¬ aVal < bVal := by omega
    sym => fsteps; tactic => simp [hnotLt]
  · simp only [hle, ↓reduceIte]; have hlt : aVal < bVal := by omega
    sym => fsteps; tactic => simp [hlt]

private theorem lk_shrink_finish_wp {Γ : Env}
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    {rt lp : BitVec 64} {regs regs1 : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {outXs : List (BitVec 64)} {k lcap resVal : Nat} {Rpair : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost} (hgeom : SameRegionsGeom regs regs1)
    (hlpNe : lp ≠ 0#64) (hlpMod : lp.toNat % 16 = 0) (hlpNone : live lp = none)
    (hkLe : k ≤ outXs.length) (hkMax : k ≤ lkMaxMpzLimbs)
    (hlcapGe : outXs.length * 8 ≤ lcap) (hlcapLe : lcap ≤ 2 ^ 64)
    (hval : limbsVal (outXs.take k) = resVal)
    (hm : (array64 lp outXs ⋆ region (lp + BitVec.ofNat 64 (outXs.length * 8))
      (lcap - outXs.length * 8) ⋆
      (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆ Rpair)) m)
    (hQ : ∀ p m', LkNatOut rt regs live rm resVal p Rpair m' → Q (p, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := [i64]) "lk_finish_mpz_limbs"
      (Arg.var rt, Arg.var lp, Arg.var (BitVec.ofNat 64 k), ())
      (fun p => .ret (Arg.var p.1, ()))) m := by
  have hkTo : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hkMax; omega)]
  have hshr := array64_shrink_prefix hkLe hlcapGe hlcapLe hm
  have htkL : (outXs.take k).length = k := List.length_take_of_le hkLe
  refine wp_call_spec hFinish ?_; dsimp only [vals, Arg.val]
  exact ⟨regs, regs1, live, rm, outXs.take k, lcap, resVal, Rpair,
    hgeom, hlpNe, hlpMod, hlpNone, by rw [hkTo, htkL], by rw [htkL]; exact hkMax,
    by rw [htkL]; omega, hlcapLe, hval, by rw [htkL]; framecalc using hshr,
    fun p m' hout => by dsimp only [wp]; exact hQ p m' hout⟩

theorem lk_nat_sub_wp (Γ : Env)
    (hBle : Γ.Has "lk_nat_ble" lkNatBleSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec) :
    ∀ xs m Q X, lkNatSubSpec xs m Q X → Func.wp Γ lk_nat_sub.body xs m Q X := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, bVal, R, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_sub, lk_nat_sub_body]
  refine wp_call_spec hBle ?_; dsimp only [vals, Arg.val]
  refine ⟨aVal, bVal, MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R,
    by framecalc using hm, ?_⟩
  by_cases hle : aVal ≤ bVal
  · simp only [hle, ↓reduceIte]
    have hsub0 : aVal - bVal = 0 := by omega
    sym => fsteps; ftactic =>
        refine Or.inr ?_
        unfold LkNatOut
        simp only [hsub0, show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; omega, ↓reduceIte]
        exact ⟨by decide, regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
  · simp only [hle, ↓reduceIte]
    have hltBA : bVal < aVal := by omega
    have hDisj : ((LkNatMem a aVal ⋆ LkNatMem b bVal) ⋆
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m := by
      rcases sep_or_l.mp (sep_cast hm (by ac_rfl) :
          (LkNatPairMem a b aVal bVal ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
        with hAl | hDj
      · rw [sep_pure_l, sep_pure_l] at hAl; omega
      · exact hDj
    by_cases ha : aVal ≤ lkMaxSmallNat
    · have hb : bVal ≤ lkMaxSmallNat := by omega
      obtain ⟨_, haSc, haUnbox, _⟩ := lkNatMem_scalar_props (o := a)
        (R := LkNatMem b bVal ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) ha
        (sep_cast hDisj (by ac_rfl))
      obtain ⟨_, _, hbUnbox, _⟩ := lkNatMem_scalar_props (o := b)
        (R := LkNatMem a aVal ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) hb
        (sep_cast hDisj (by ac_rfl))
      have haOdd : (a &&& 1#64) ≠ 0#64 := bne_iff_ne.mp haSc
      have hshA : (a >>> (1 : BitVec 64)).toNat = aVal := bv64_shr1_toNat haUnbox
      have hshB : (b >>> (1 : BitVec 64)).toNat = bVal := bv64_shr1_toNat hbUnbox
      have hsubBv : (a >>> (1 : BitVec 64)) - (b >>> (1 : BitVec 64)) =
          BitVec.ofNat 64 (aVal - bVal) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), hshA, hshB,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at ha; omega)]
      sym => fsteps; ftactic =>
          refine Or.inr ?_
          unfold LkNatOut
          simp only [show aVal - bVal ≤ lkMaxSmallNat by omega, ↓reduceIte]
          exact ⟨by change (((a >>> (1 : BitVec 64)) - (b >>> (1 : BitVec 64))) <<<
                      (1 : BitVec 64)) ||| (1 : BitVec 64) = _
                    rw [hsubBv]; exact lkBox_eq_shl1 _,
            regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
    · obtain ⟨eA, maA, msA, mdA, lsA, lcA, haSc, hpayA, hwfA, hmdA, hszA, hlenMaxA, hposA, htopA,
        hvalA, hmA⟩ := lkNatMem_mpz_props (o := a) (n := aVal)
          (R := LkNatMem b bVal ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) (by omega)
          (sep_cast hDisj (by ac_rfl))
      have haEv : (a &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar haSc
      have hna64 := bv32_zext64_toNat hszA
      have hnaNe0 : msA.setWidth 64 ≠ 0#64 := fun hz => by
        have := congrArg BitVec.toNat hz; rw [hna64] at this; change lsA.length = 0 at this; omega
      have hnaLtMax : (msA.setWidth 64).toNat < 0x0FFFFFFF := by
        rw [hna64]; unfold lkMaxMpzLimbs at hlenMaxA; exact hlenMaxA
      let Ra : Mem 64 → Prop :=
        LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆ cell (t := i32) (a + 8#64) maA ⋆
        cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆
        region (a + 24#64) (eA.cap - 24) ⋆
        region (mdA + BitVec.ofNat 64 (lsA.length * 8)) (lcA - lsA.length * 8)
      have hcloseA : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
          (Ra ⋆ array64 mdA lsA ⋆ LkNatMem b bVal ⋆ G) m' →
          (LkNatPairMem a b aVal bVal ⋆ G) m' := by
        intro G m' hm'
        have hA : (eA.atPtr a ⋆ (LkNatMem b bVal ⋆ G)) m' := by
          unfold LkHeapObj.atPtr; rw [hpayA]; unfold LkObjPayload.atPtr
          simp only [hmdA, ↓reduceIte]; dsimp only [Ra] at hm'; framecalc using hm'
        have h1 := lkNatMem_of_mpz (R := LkNatMem b bVal ⋆ G) (by omega) haSc hpayA hwfA hmdA
          hszA hlenMaxA hposA htopA hvalA hA
        exact sep_mono (P := LkNatMem a aVal ⋆ LkNatMem b bVal) (fun _ h => Or.inr h)
          (sep_cast h1 (by ac_rfl))
      by_cases hb : bVal ≤ lkMaxSmallNat
      · obtain ⟨_, hbSc, hbUnbox, _⟩ := lkNatMem_scalar_props (o := b)
          (R := eA.atPtr a ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) hb
          (sep_cast hmA (by ac_rfl))
        have hbOdd : (b &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hbSc
        have hshB : (b >>> (1 : BitVec 64)).toNat = bVal := bv64_shr1_toNat hbUnbox
        have hna1ToNat : (msA.setWidth 64 + 1#64).toNat = lsA.length + 1 := by
          rw [BitVec.toNat_add, hna64, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
        have hshl3 := bv64_shl3_toNat hna1ToNat (by unfold lkMaxMpzLimbs at hlenMaxA; omega)
        have hnaShl3 := bv64_shl3_eq hna64
        unfold LkHeapObj.atPtr at hmA; rw [hpayA] at hmA
        unfold LkObjPayload.atPtr at hmA; simp only [hmdA, ↓reduceIte] at hmA
        sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (fun p m' => p.1 = msA.setWidth 64 + 1#64 ∧ m' = m)
              (fun _ ⟨words, ⟨⟩⟩ m' ⟨hwEq, hm'Eq⟩ => ?_)
              (fun Jw hJw => by sym => fsteps; tactic => exact ⟨rfl, rfl⟩)
            dsimp only at hwEq; subst hwEq; subst hm'Eq
            sym => fsteps_nogrp; ftactic =>
                refine wp_call_spec hMalloc ?_; dsimp only [vals, Arg.val]
                refine ⟨regs, live, lkRtMetaMem rt rm ⋆ LkNatMem b bVal ⋆ Ra ⋆ array64 mdA lsA ⋆ R,
                  by dsimp only [Ra]; framecalc using hmA, ?_⟩
                rintro lp m1 (⟨rfl, _, hm1⟩ |
                  ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
                · sym => fsteps; ftactic =>
                      have hm1' := hcloseA (m' := m1)
                        (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)
                        (by framecalc using hm1)
                      exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, sep_cast hm1' (by ac_rfl)⟩
                · change ((msA.setWidth 64 + 1#64) <<< (3 : BitVec 64)).toNat ≤ lcap at hlcapGe
                  rw [hshl3] at hlcapGe
                  have hlcapLe : lcap ≤ 2 ^ 64 := by omega
                  let Rsc := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                    lkRtMetaMem rt rm ⋆ LkNatMem b bVal ⋆ Ra ⋆ array64 mdA lsA ⋆ R
                  obtain ⟨dstXs, hdstLen, hm1a⟩ := region_split_array64 (p := lp)
                    (n := lsA.length + 1) (cap := lcap) (R := Rsc)
                    hlcapGe hlcapLe (sep_cast hm1 (by dsimp only [Rsc]; ac_rfl))
                  clear hm1 hmA
                  let ub := b >>> (1 : BitVec 64)
                  let nbBv : BitVec 64 := if ub = 0#64 then 0#64 else 1#64
                  have hnaMul8 : (msA.setWidth 64 * 8#64).toNat / 8 = lsA.length := by
                    rw [BitVec.toNat_mul, hna64, show (8#64 : BitVec 64).toNat = 8 from rfl,
                      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega),
                      Nat.mul_div_left _ (by decide)]
                  have hnaLtDst : (msA.setWidth 64 * 8#64).toNat / 8 < dstXs.length := by omega
                  sym => fsteps_nogrp; ftactic =>
                      refine wp_join_group
                        (fun p m2 => p.1 = lp + BitVec.ofNat 64 (lsA.length * 8) ∧ p.2.1 = nbBv ∧
                          (array64 lp (dstXs.take lsA.length) ⋆
                           array64 (lp + BitVec.ofNat 64 (lsA.length * 8)) [ub] ⋆
                           region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                             (lcap - (lsA.length + 1) * 8) ⋆ Rsc) m2)
                        (fun _ ⟨bPtr, nb', ⟨⟩⟩ m2 ⟨hbPtr, hnb', hm2⟩ => ?_) (fun Jb hJb => ?_)
                      · dsimp only at hbPtr hnb'; subst hbPtr; subst hnb'
                        dsimp only [Rsc, Ra] at hm2
                        sym => fsteps_nogrp; ftactic =>
                            refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
                            have htakeA : limbsVal (lsA.take (msA.setWidth 64).toNat) = aVal := by
                              rw [hna64, List.take_length, hvalA]
                            have htakeB : limbsVal ([ub].take nbBv.toNat) = bVal := by
                              dsimp only [nbBv]; by_cases hub0 : ub = 0#64
                              · simp only [hub0, ↓reduceIte]
                                have : bVal = 0 := by
                                  rw [← hshB]; change ub.toNat = 0; rw [hub0]; rfl
                                simp [this]
                              · simp only [hub0, ↓reduceIte]; change limbsVal ([ub].take 1) = bVal
                                rw [show [ub].take 1 = [ub] from rfl, limbsVal_singleton]
                                exact hshB
                            refine ⟨lsA, [ub], dstXs.take lsA.length,
                              region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                                (lcap - (lsA.length + 1) * 8) ⋆
                              MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                              lkRtMetaMem rt rm ⋆ LkNatMem b bVal ⋆ Ra ⋆ R,
                              by rw [hna64]; exact Nat.le_refl _,
                              by dsimp only [nbBv]; split <;> simp,
                              by rw [hna64, List.length_take_of_le (by omega)]; exact Nat.le_refl _,
                              by rw [htakeA, htakeB]; omega,
                              by dsimp only [Ra]; framecalc using hm2, ?_⟩
                            intro outXs' m3 houtLen htnLeOut hvalOut hm3
                            rw [htakeA, htakeB] at htnLeOut hvalOut ⊢
                            have houtLenEq : outXs'.length = lsA.length := by
                              rw [houtLen, List.length_take_of_le (by omega)]
                            have htnLeA : limbLenNat (aVal - bVal) ≤ lsA.length := by
                              rwa [List.length_take_of_le (by omega)] at htnLeOut
                            have hjoin : (array64 lp (outXs' ++ [ub]) ⋆
                                region (lp + BitVec.ofNat 64 ((outXs' ++ [ub]).length * 8))
                                  (lcap - (outXs' ++ [ub]).length * 8) ⋆
                                (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                                 lkRtMetaMem rt rm ⋆ (LkNatPairMem a b aVal bVal ⋆ R))) m3 := by
                              have hm3c := hcloseA (m' := m3)
                                (G := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                                  lkRtMetaMem rt rm ⋆ array64 lp outXs' ⋆
                                  array64 (lp + BitVec.ofNat 64 (lsA.length * 8)) [ub] ⋆
                                  region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                                    (lcap - (lsA.length + 1) * 8) ⋆ R) (by framecalc using hm3)
                              rw [array64_append, houtLenEq,
                                show BitVec.ofNat 64 (8 * lsA.length) =
                                  BitVec.ofNat 64 (lsA.length * 8) by rw [Nat.mul_comm],
                                List.length_append, List.length_singleton, houtLenEq]
                              framecalc using hm3c
                            exact lk_shrink_finish_wp (outXs := outXs' ++ [ub])
                              hFinish hgeom1 hlpNe hlpMod hlpNone
                              (by simp [houtLenEq]; omega)
                              (by unfold lkMaxMpzLimbs at hlenMaxA ⊢; omega)
                              (by simp [houtLenEq]; exact hlcapGe) hlcapLe
                              (by rw [List.take_append_of_le_length (by omega)]; exact hvalOut)
                              hjoin (fun p m' hout => hQ p m' (Or.inr hout))
                      · sym => fsteps_nogrp; ftactic =>
                            rename_i m2 pk hpk hpkLen hm2
                            have hpkSplit : pk = dstXs.take lsA.length ++ [ub] := by
                              rw [hpk, hszA]; exact list_set_last_split hdstLen
                            have hm2s : (array64 lp (dstXs.take lsA.length) ⋆
                                array64 (lp + BitVec.ofNat 64 (lsA.length * 8)) [ub] ⋆
                                region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                                  (lcap - (lsA.length + 1) * 8) ⋆ Rsc) m2 := by
                              rw [hpkSplit, array64_append, List.length_take_of_le (by omega),
                                show BitVec.ofNat 64 (8 * lsA.length) =
                                  BitVec.ofNat 64 (lsA.length * 8) by rw [Nat.mul_comm]] at hm2
                              framecalc using hm2
                            refine wp_join_group (fun p m' => p.1 = nbBv ∧ m' = m2)
                              (fun _ ⟨nb0, ⟨⟩⟩ m' ⟨hnb0, hm'⟩ => by
                                dsimp only [Blocks.get, wp, vals, Arg.val] at hnb0 ⊢
                                subst hnb0; subst hm'
                                exact hJb (lp + (msA.setWidth 64 <<< (3 : BitVec 64)), nbBv, ()) m2
                                  ⟨by rw [hnaShl3], rfl, hm2s⟩) (fun Jn hJn => ?_)
                            by_cases hub0 : ub = 0#64
                            · sym => fsteps; tactic => simp [nbBv, hub0]
                            · sym => fsteps; tactic => simp [nbBv, hub0]
      · obtain ⟨eB, maB, msB, mdB, lsB, lcB, hbSc, hpayB, hwfB, hmdB, hszB, hlenMaxB, hposB, htopB,
          hvalB, hmAB⟩ := lkNatMem_mpz_props (o := b) (n := bVal)
            (R := eA.atPtr a ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) (by omega)
            (sep_cast hmA (by ac_rfl))
        have hbEv : (b &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar hbSc
        have hnb64 := bv32_zext64_toNat hszB
        have hshl3 := bv64_shl3_toNat hna64 (by unfold lkMaxMpzLimbs at hlenMaxA; omega)
        let Rb : Mem 64 → Prop :=
          LeanObjHdr.bytesRep.atPtr b eB.hdr ⋆ cell (t := i32) (b + 8#64) maB ⋆
          cell (t := i32) (b + 12#64) msB ⋆ cell64 (b + 16#64) mdB ⋆
          region (b + 24#64) (eB.cap - 24) ⋆
          region (mdB + BitVec.ofNat 64 (lsB.length * 8)) (lcB - lsB.length * 8)
        have hcloseAB : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
            (Ra ⋆ array64 mdA lsA ⋆ Rb ⋆ array64 mdB lsB ⋆ G) m' →
            (LkNatPairMem a b aVal bVal ⋆ G) m' := by
          intro G m' hm'
          have hB : (eB.atPtr b ⋆ (Ra ⋆ array64 mdA lsA ⋆ G)) m' := by
            unfold LkHeapObj.atPtr; rw [hpayB]; unfold LkObjPayload.atPtr
            simp only [hmdB, ↓reduceIte]; dsimp only [Rb] at hm'; framecalc using hm'
          have hB1 := lkNatMem_of_mpz (by omega) hbSc hpayB hwfB hmdB hszB hlenMaxB
            hposB htopB hvalB hB
          exact hcloseA (by framecalc using hB1)
        clear hmA
        unfold LkHeapObj.atPtr at hmAB; rw [hpayA, hpayB] at hmAB
        unfold LkObjPayload.atPtr at hmAB; simp only [hmdA, hmdB, ↓reduceIte] at hmAB
        sym => fsteps_nogrp; ftactic =>
            refine wp_join_group (fun p m' => p.1 = msA.setWidth 64 ∧ m' = m)
              (fun _ ⟨words, ⟨⟩⟩ m' ⟨hwEq, hm'Eq⟩ => ?_)
              (fun Jw hJw => by sym => fsteps; tactic => exact ⟨rfl, rfl⟩)
            dsimp only at hwEq; subst hwEq; subst hm'Eq
            sym => fsteps_nogrp; ftactic =>
                refine wp_call_spec hMalloc ?_; dsimp only [vals, Arg.val]
                refine ⟨regs, live,
                  lkRtMetaMem rt rm ⋆ Ra ⋆ array64 mdA lsA ⋆ Rb ⋆ array64 mdB lsB ⋆ R,
                  by dsimp only [Ra, Rb]; framecalc using hmAB, ?_⟩
                rintro lp m1 (⟨rfl, _, hm1⟩ |
                  ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
                · sym => fsteps; ftactic =>
                      have hm1' := hcloseAB (m' := m1)
                        (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)
                        (by framecalc using hm1)
                      exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, sep_cast hm1' (by ac_rfl)⟩
                · change (msA.setWidth 64 <<< (3 : BitVec 64)).toNat ≤ lcap at hlcapGe
                  rw [hshl3] at hlcapGe
                  have hlcapLe : lcap ≤ 2 ^ 64 := by omega
                  obtain ⟨dstXs, hdstLen, hm1a⟩ := region_split_array64 (p := lp) (n := lsA.length)
                    (cap := lcap) (R := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                      lkRtMetaMem rt rm ⋆ Ra ⋆ array64 mdA lsA ⋆ Rb ⋆ array64 mdB lsB ⋆ R)
                    hlcapGe hlcapLe (sep_cast hm1 (by ac_rfl))
                  clear hm1 hmAB
                  sym => fsteps_nogrp; ftactic =>
                      refine wp_join_group
                        (fun p m2 => p.1 = mdB ∧ p.2.1 = msB.setWidth 64 ∧ m2 = m1)
                        (fun _ ⟨bPtr, nb', ⟨⟩⟩ m2 ⟨hbPtr, hnb', hm2⟩ => ?_)
                        (fun Jb hJb => by
                          dsimp only [Ra, Rb] at hm1a
                          sym => fsteps; tactic => exact ⟨rfl, rfl, rfl⟩)
                      dsimp only at hbPtr hnb'; subst bPtr; subst nb'; subst hm2
                      dsimp only [Ra, Rb] at hm1a
                      sym => fsteps_nogrp; ftactic =>
                          refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
                          have htakeA : limbsVal (lsA.take (msA.setWidth 64).toNat) = aVal := by
                            rw [hna64, List.take_length, hvalA]
                          have htakeB : limbsVal (lsB.take (msB.setWidth 64).toNat) = bVal := by
                            rw [hnb64, List.take_length, hvalB]
                          refine ⟨lsA, lsB, dstXs,
                            region (lp + BitVec.ofNat 64 (lsA.length * 8)) (lcap - lsA.length * 8) ⋆
                            MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                            lkRtMetaMem rt rm ⋆ Ra ⋆ Rb ⋆ R,
                            by rw [hna64]; exact Nat.le_refl _,
                            by rw [hnb64]; exact Nat.le_refl _,
                            by rw [hna64, hdstLen]; exact Nat.le_refl _,
                            by rw [htakeA, htakeB]; omega,
                            by dsimp only [Ra, Rb]; framecalc using hm1a, ?_⟩
                          intro outXs' m3 houtLen htnLeOut hvalOut hm3
                          rw [htakeA, htakeB] at htnLeOut hvalOut ⊢
                          have houtLenEq : outXs'.length = lsA.length := houtLen.trans hdstLen
                          have htnLeA : limbLenNat (aVal - bVal) ≤ lsA.length := by
                            rwa [hdstLen] at htnLeOut
                          have hm3c := hcloseAB (m' := m3)
                            (G := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                              lkRtMetaMem rt rm ⋆ array64 lp outXs' ⋆
                              region (lp + BitVec.ofNat 64 (lsA.length * 8))
                                (lcap - lsA.length * 8) ⋆ R) (by framecalc using hm3)
                          exact lk_shrink_finish_wp hFinish hgeom1 hlpNe hlpMod hlpNone
                            (by omega) (by unfold lkMaxMpzLimbs at hlenMaxA ⊢; omega)
                            (by rw [houtLenEq]; exact hlcapGe) hlcapLe hvalOut
                            (by rw [houtLenEq]; framecalc using hm3c)
                            (fun p m' hout => hQ p m' (Or.inr hout))

end

/-! ## 4. WP Proof: `lk_nat_mul` (Scalar, Mixed, Disjoint `bn_mul`, & Aliased `bn_mul_sqr`) -/

private theorem lkNatView_scalar_props {o : BitVec 64} {n : Nat}
    (hwf : lkNatViewWf o n none) :
    n ≤ lkMaxSmallNat ∧ isTaggedScalar o = true ∧ (lkUnbox o).toNat = n := by
  obtain ⟨hle, rfl⟩ := hwf
  have hbv : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]
  exact ⟨hle, isTaggedScalar_lkBox _, by rw [lkBox_unbox_small _ (by rw [hbv]; exact hle), hbv]⟩

private theorem lk_nat_mul_sc_sc_wp (Γ : Env)
    (hAllocU64 : Γ.Has "lk_alloc_mpz_u64" lkAllocMpzU64Spec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    (rt pool a b : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
    (aVal bVal : Nat) (R : Mem 64 → Prop)
    (hwfA : lkNatViewWf a aVal none) (hwfB : lkNatViewWf b bVal none)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b none none ⋆ R) m)
    (hQ : ∀ p m',
      LkNatOut rt regs live rm (aVal * bVal) p (lkNatPairViewMem a b none none ⋆ R) m' →
      (p ≠ 0#64 → limbLenNat (aVal * bVal) ≤ lkMaxMpzLimbs) → Q (p, ()) m') :
    Func.wp Γ lk_nat_mul.body (rt, pool, a, b, ()) m Q X := by
  dsimp only [Func.wp, lk_nat_mul, lk_nat_mul_body]
  obtain ⟨ha, haSc, haU⟩ := lkNatView_scalar_props hwfA
  obtain ⟨hb, hbSc, hbU⟩ := lkNatView_scalar_props hwfB
  have haOdd : (a &&& 1#64) ≠ 0#64 := bne_iff_ne.mp haSc
  have hbOdd : (b &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hbSc
  let ua := a >>> 1; let ub := b >>> 1; let lo := ua * ub
  let hi := BitVec.ofNat 64 (ua.toNat * ub.toNat / 2 ^ 64)
  have hprod : lo.toNat + 2 ^ 64 * hi.toNat = aVal * bVal := by
    have hmul := umul128_nat ua ub; dsimp only at hmul
    rw [show lo.toNat = (BitVec.ofNat 64 (ua.toNat * ub.toNat)).toNat by
          simp [lo, BitVec.toNat_mul, BitVec.toNat_ofNat],
        show hi.toNat = (BitVec.ofNat 64 ((ua.toNat * ub.toNat) >>> 64)).toNat by
          simp [hi, Nat.shiftRight_eq_div_pow], hmul,
        show ua.toNat = aVal from haU, show ub.toNat = bVal from hbU]
  have hlenBound : limbLenNat (aVal * bVal) ≤ lkMaxMpzLimbs :=
    Nat.le_trans (limbLenNat_mul_le (na := 1) (nb := 1)
      (by unfold lkMaxSmallNat at ha; omega) (by unfold lkMaxSmallNat at hb; omega))
      (by unfold lkMaxMpzLimbs; decide)
  sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun _ _ => False) (fun _ _ _ hF => hF.elim) (fun _ _ => ?_)
      sym =>
        fsteps_nogrp
        · ftactic =>
            have hhi0 : hi = 0#64 := by assumption
            have hprodLo : aVal * bVal = lo.toNat := by rw [← hprod, hhi0]; simp
            have hle : lo.toNat ≤ lkMaxSmallNat := by
              unfold lkMaxSmallNat; dsimp only [lo, ua, ub]; c0_grind
            unfold LkNatOut; simp only [hprodLo, hle, ↓reduceIte]
            exact ⟨by change (lo <<< (1 : BitVec 64)) ||| (1 : BitVec 64) = _
                      rw [BitVec.ofNat_toNat]; exact lkBox_eq_shl1 lo,
              regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
        · ftactic => intro _; exact hlenBound
        · ftactic =>
            have hhi0 : hi = 0#64 := by assumption
            have hprodLo : aVal * bVal = lo.toNat := by rw [← hprod, hhi0]; simp
            have hgt : lkMaxSmallNat < lo.toNat := by
              unfold lkMaxSmallNat; dsimp only [lo, ua, ub]; c0_grind
            have hnotSmall : ¬ aVal * bVal ≤ lkMaxSmallNat := by omega
            have hloNe0 : lo ≠ 0#64 := fun hz => by
              rw [hz] at hgt; unfold lkMaxSmallNat at hgt; simp at hgt
            have hnl1 : limbLenNat (aVal * bVal) = 1 := by
              rw [hprodLo]; have h := limbLenNat_eq_of_nonzero_last (xs := [lo]) (by simp)
                (by simpa using hloNe0)
              rw [limbsVal_singleton] at h; exact h.symm
            refine wp_call_spec hAllocU64 ?_; dsimp only [vals, Arg.val]
            refine ⟨regs, live, rm, lkNatPairViewMem a b none none ⋆ R,
              by framecalc using hm, ?_⟩
            rintro p m1 (⟨rfl, regs', hgeom', hm1⟩ |
              ⟨regs', lp, lcap, zcap, hgeom', hpNe, hpSc, hpMod, hlpNe, hlpNeP, hlpMod,
                h8le, h24le, hlpNone, hpNone, hm1⟩)
            · dsimp only [wp]
              refine hQ 0#64 m1 ?_ (fun _ => hlenBound)
              unfold LkNatOut; simp only [hnotSmall, ↓reduceIte]
              exact Or.inl ⟨trivial, regs', hgeom', hm1⟩
            · dsimp only [wp]
              refine hQ p m1 (by
                unfold LkNatOut; simp only [hnotSmall, ↓reduceIte]
                exact Or.inr ⟨regs', lp, [lo], lcap, zcap, hgeom', hpNe, hpSc, hpMod,
                  hlpNe, hlpNeP, hlpMod, by simp [hnl1], Nat.zero_lt_succ 0,
                  by simpa using hloNe0, by rw [limbsVal_singleton, hprodLo],
                  by simpa using h8le, h24le, hlpNone, hpNone,
                  by simpa only [List.length_singleton, lo, ua, ub,
                       BitVec.ushiftRight_eq'] using hm1⟩) (fun _ => hlenBound)
        · ftactic =>
            have hhiNe0 : hi ≠ 0#64 := by assumption
            have hhiPos : 0 < hi.toNat := bv64_toNat_pos_of_ne hhiNe0
            have hnotSmall : ¬ aVal * bVal ≤ lkMaxSmallNat := by
              unfold lkMaxSmallNat; have : 2 ^ 64 ≤ 2 ^ 64 * hi.toNat :=
                Nat.le_mul_of_pos_right _ hhiPos
              omega
            refine wp_call_spec hMalloc ?_; dsimp only [vals, Arg.val]
            refine ⟨regs, live, lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b none none ⋆ R,
              by framecalc using hm, ?_⟩
            rintro lp0 m1 (⟨rfl, _, hm1⟩ |
              ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
            · sym =>
                fsteps
                · ftactic =>
                    unfold LkNatOut; simp only [hnotSmall, ↓reduceIte]
                    exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, sep_cast hm1 (by ac_rfl)⟩
                · ftactic => intro h; exact absurd rfl h
            · change (16#64 : BitVec 64).toNat ≤ lcap at hlcapGe
              have hlcapLe : lcap ≤ 2 ^ 64 := by omega
              obtain ⟨dstXs, hdstLen, hm1a⟩ := region_split_array64 (p := lp0) (n := 2)
                (cap := lcap) (R := MultiHeapInv rt regs1 (AllocMap.insert live lp0 lcap) ⋆
                  lkRtMetaMem rt rm ⋆ lkNatPairViewMem a b none none ⋆ R)
                (by simpa using hlcapGe) hlcapLe (sep_cast hm1 (by ac_rfl))
              clear hm1
              have h0Lt : 0 < dstXs.length := by omega
              have h1Lt : 1 < dstXs.length := by omega
              sym => fsteps_nogrp; ftactic =>
                  rename_i m1' pk0 hpk0 hpk0Len hm1' m2 pk1 hpk1 hpk1Len hm2
                  have hpk1Eq : pk1 = [lo, hi] := by
                    rcases dstXs with _ | ⟨d0, _ | ⟨d1, _ | _⟩⟩ <;> simp at hdstLen
                    simp [hpk1, hpk0, lo, hi, ua, ub]
                  rw [hpk1Eq] at hm2
                  refine wp_call_spec hFinish ?_; dsimp only [vals, Arg.val]
                  refine ⟨regs, regs1, live, rm, [lo, hi], lcap, aVal * bVal,
                    lkNatPairViewMem a b none none ⋆ R, hgeom1, hlpNe, hlpMod, hlpNone,
                    rfl, by unfold lkMaxMpzLimbs; simp, by simpa using hlcapGe, hlcapLe,
                    by simp only [limbsVal, Nat.mul_zero, Nat.add_zero]; exact hprod,
                    by simp only [List.length_cons, List.length_nil]; framecalc using hm2,
                    fun p m' hout => by dsimp only [wp]; exact hQ p m' hout (fun _ => hlenBound)⟩

private theorem lk_nat_mul_mixed_body_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    (rt pool a b mpzO v : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
    (aVal bVal mpzVal vVal : Nat) (va vb : Option (BitVec 32 × BitVec 64 × List (BitVec 64)))
    (msM : BitVec 32) (mdM : BitVec 64) (lsM : List (BitVec 64)) (R : Mem 64 → Prop)
    (hmpzGt : lkMaxSmallNat < mpzVal) (hvLe : vVal ≤ lkMaxSmallNat)
    (hvToNat : v.toNat = vVal) (hprodEq : mpzVal * vVal = aVal * bVal)
    (hszM : msM.toNat = lsM.length) (hposM : 0 < lsM.length) (hvalM : limbsVal lsM = mpzVal)
    (hmM : (cell (t := i32) (mpzO + 12#64) msM ⋆ cell64 (mpzO + 16#64) mdM ⋆ array64 mdM lsM ⋆
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
    (hclose : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
      (cell (t := i32) (mpzO + 12#64) msM ⋆ cell64 (mpzO + 16#64) mdM ⋆ array64 mdM lsM ⋆ G) m' →
      (lkNatPairViewMem a b va vb ⋆ G) m')
    (hQ : ∀ p m',
      LkNatOut rt regs live rm (aVal * bVal) p (lkNatPairViewMem a b va vb ⋆ R) m' →
      (p ≠ 0#64 → limbLenNat (aVal * bVal) ≤ lkMaxMpzLimbs) → Q (p, ()) m')
    (haOr : ((a &&& 1#64) ||| (b &&& 1#64)) ≠ 0#64)
    (hnotBoth : ¬ (a &&& 1#64 ≠ 0#64 ∧ b &&& 1#64 ≠ 0#64))
    (hmpzSel : mpzO = if (a &&& 1#64) ≠ 0#64 then b else a)
    (hvSel : v = if (a &&& 1#64) ≠ 0#64 then a >>> (1 : BitVec 64) else b >>> (1 : BitVec 64)) :
    Func.wp Γ lk_nat_mul.body (rt, pool, a, b, ()) m Q X := by
  dsimp only [Func.wp, lk_nat_mul, lk_nat_mul_body]
  sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun _ m0 => m0 = m) (fun _ _ m0 hm0 => ?_) (fun J0 hJ0 => by
        by_cases ha0 : (a &&& 1#64) = 0#64
        · sym => fsteps; tactic => rfl
        · have hb0 : (b &&& 1#64) = 0#64 := Classical.byContradiction fun h => hnotBoth ⟨ha0, h⟩
          sym => fsteps; tactic => rfl)
      subst m0
      sym => fsteps_nogrp; ftactic =>
          refine wp_join_group (fun p m0 => p.1 = mpzO ∧ m0 = m)
            (fun _ ⟨m0o, ⟨⟩⟩ m0 ⟨hmo, hm0⟩ => ?_) (fun Jm hJm => by
              by_cases ha0 : (a &&& 1#64) = 0#64 <;>
                (sym => fsteps; tactic => exact ⟨by simp [hmpzSel, ha0], rfl⟩))
          dsimp only at hmo; subst m0o; subst m0
          sym => fsteps_nogrp; ftactic =>
              refine wp_join_group (fun p m0 => p.1 = v ∧ m0 = m)
                (fun _ ⟨v0, ⟨⟩⟩ m0 ⟨hv0, hm0⟩ => ?_) (fun Jv hJv => by
                  by_cases ha0 : (a &&& 1#64) = 0#64 <;>
                    (sym => fsteps; tactic => exact ⟨by simp [hvSel, ha0], rfl⟩))
              dsimp only at hv0; subst v0; subst m0
              by_cases hvZero : v = 0#64
              · have hprod0 : aVal * bVal = 0 := by
                  rw [← hprodEq, show vVal = 0 by rw [← hvToNat, hvZero]; rfl, Nat.mul_zero]
                sym =>
                  fsteps
                  · ftactic =>
                      unfold LkNatOut
                      simp only [hprod0, show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; omega,
                        ↓reduceIte]
                      exact ⟨by decide, regs, sameRegionsGeom_refl regs,
                        sep_cast (hclose hmM) (by ac_rfl)⟩
                  · ftactic => intro _; simp [hprod0, limbLenNat]
              · have hvPos : 0 < vVal := by rw [← hvToNat]; exact bv64_toNat_pos_of_ne hvZero
                have hnotSmall : ¬ aVal * bVal ≤ lkMaxSmallNat := by
                  rw [← hprodEq]
                  have := Nat.le_mul_of_pos_right mpzVal hvPos; omega
                have hnm64 := bv32_zext64_toNat hszM
                have hnmNe0 : msM.setWidth 64 ≠ 0#64 := fun hz => by
                  have := congrArg BitVec.toNat hz; rw [hnm64] at this
                  change lsM.length = 0 at this; omega
                by_cases hnmBig : 0x0FFFFFFE ≤ lsM.length
                · have hgeBv : (0x0FFFFFFE#64 : BitVec 64).ule (msM.setWidth 64) = true := by
                    unfold BitVec.ule; rw [hnm64]; simp [hnmBig]
                  sym =>
                    fsteps
                    · ftactic =>
                        unfold LkNatOut; simp only [hnotSmall, ↓reduceIte]
                        exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs,
                          sep_cast (hclose hmM) (by ac_rfl)⟩
                    · ftactic => intro h; exact absurd rfl h
                · have hnmLt : lsM.length < 0x0FFFFFFE := by omega
                  have hltBv : (0x0FFFFFFE#64 : BitVec 64).ule (msM.setWidth 64) = false := by
                    unfold BitVec.ule; rw [hnm64]; simp [show ¬ 0x0FFFFFFE ≤ lsM.length by omega]
                  have hnm1 : (msM.setWidth 64 + 1#64).toNat = lsM.length + 1 := by
                    rw [BitVec.toNat_add, hnm64, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  have hnm2 : (msM.setWidth 64 + 2#64).toNat = lsM.length + 2 := by
                    rw [BitVec.toNat_add, hnm64, show (2#64 : BitVec 64).toNat = 2 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  have hshl3 := bv64_shl3_toNat hnm2 (by omega)
                  have hnm1Shl3 := bv64_shl3_eq hnm1
                  have hprodBound : limbLenNat (aVal * bVal) ≤ lsM.length + 1 := by
                    rw [← hprodEq]
                    exact limbLenNat_mul_le (hvalM ▸ limbsVal_lt_pow lsM)
                      (by unfold lkMaxSmallNat at hvLe; omega : vVal < 2 ^ (64 * 1))
                  have hlenMax : limbLenNat (aVal * bVal) ≤ lkMaxMpzLimbs := by
                    unfold lkMaxMpzLimbs; omega
                  sym => fsteps_nogrp; ftactic =>
                      refine wp_call_spec hMalloc ?_; dsimp only [vals, Arg.val]
                      refine ⟨regs, live, lkRtMetaMem rt rm ⋆ cell (t := i32) (mpzO + 12#64) msM ⋆
                        cell64 (mpzO + 16#64) mdM ⋆ array64 mdM lsM ⋆ R,
                        by framecalc using hmM, ?_⟩
                      rintro lp1 m1 (⟨rfl, _, hm1⟩ |
                        ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone,
                          hm1⟩)
                      · sym =>
                          fsteps
                          · ftactic =>
                              unfold LkNatOut; simp only [hnotSmall, ↓reduceIte]
                              have hm1' := hclose (m' := m1)
                                (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)
                                (by framecalc using hm1)
                              exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs,
                                sep_cast hm1' (by ac_rfl)⟩
                          · ftactic => intro h; exact absurd rfl h
                      · change ((msM.setWidth 64 + 2#64) <<< (3 : BitVec 64)).toNat ≤ lcap
                          at hlcapGe
                        rw [hshl3] at hlcapGe
                        have hlcapLe : lcap ≤ 2 ^ 64 := by omega
                        obtain ⟨dstXs, hdstLen, hm1a⟩ := region_split_array64 (p := lp1)
                          (n := lsM.length + 2) (cap := lcap)
                          (R := MultiHeapInv rt regs1 (AllocMap.insert live lp1 lcap) ⋆
                            lkRtMetaMem rt rm ⋆ cell (t := i32) (mpzO + 12#64) msM ⋆
                            cell64 (mpzO + 16#64) mdM ⋆ array64 mdM lsM ⋆ R)
                          hlcapGe hlcapLe (sep_cast hm1 (by ac_rfl))
                        clear hm1 hmM
                        have hnm1Mul8 : ((msM.setWidth 64 + 1#64) * 8#64).toNat / 8 =
                            lsM.length + 1 := by
                          rw [BitVec.toNat_mul, hnm1, show (8#64 : BitVec 64).toNat = 8 from rfl,
                            Nat.mod_eq_of_lt (by omega), Nat.mul_div_left _ (by decide)]
                        have hnm1LtDst : ((msM.setWidth 64 + 1#64) * 8#64).toNat / 8 <
                            dstXs.length := by omega
                        sym => fsteps_nogrp; ftactic =>
                            rename_i m2 pk hpk hpkLen hm2
                            have hpkSplit : pk = dstXs.take (lsM.length + 1) ++ [v] := by
                              rw [hpk, hszM]; exact list_set_last_split hdstLen
                            rw [hpkSplit, array64_append, List.length_take_of_le (by omega),
                              show BitVec.ofNat 64 (8 * (lsM.length + 1)) =
                                BitVec.ofNat 64 ((lsM.length + 1) * 8) by rw [Nat.mul_comm]] at hm2
                            have hm2s : (array64 mdM lsM ⋆
                                array64 (lp1 + ((msM.setWidth 64 + 1#64) <<< (3 : BitVec 64))) [v] ⋆
                                array64 lp1 (dstXs.take (lsM.length + 1)) ⋆
                                (region (lp1 + BitVec.ofNat 64 ((lsM.length + 2) * 8))
                                  (lcap - (lsM.length + 2) * 8) ⋆
                                 MultiHeapInv rt regs1 (AllocMap.insert live lp1 lcap) ⋆
                                 lkRtMetaMem rt rm ⋆ cell (t := i32) (mpzO + 12#64) msM ⋆
                                 cell64 (mpzO + 16#64) mdM ⋆ R)) m2 := by
                              rw [hnm1Shl3]; framecalc using hm2
                            refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                            have htakeM : limbsVal (lsM.take (msM.setWidth 64).toNat) = mpzVal := by
                              rw [hnm64, List.take_length, hvalM]
                            have htakeV : limbsVal ([v].take (BitVec.toNat (1 : BitVec 64))) =
                                vVal := by
                              change limbsVal ([v].take 1) = vVal
                              rw [show [v].take 1 = [v] from rfl, limbsVal_singleton]; exact hvToNat
                            refine ⟨lsM, [v], dstXs.take (lsM.length + 1), _,
                              by rw [hnm64]; exact Nat.le_refl _, by simp,
                              by rw [hnm64, List.length_take_of_le (by omega)]; exact Nat.le_refl _,
                              by rw [hnm64]; change lsM.length + 1 < 2 ^ 64; omega, hm2s, ?_⟩
                            intro outXs' m3 houtLen htnLeOut hvalOut hm3
                            rw [htakeM, htakeV, hprodEq] at htnLeOut hvalOut ⊢
                            have houtLenEq : outXs'.length = lsM.length + 1 := by
                              rw [houtLen, List.length_take_of_le (by omega)]
                            have hjoin : (array64 lp1 (outXs' ++ [v]) ⋆
                                region (lp1 + BitVec.ofNat 64 ((outXs' ++ [v]).length * 8))
                                  (lcap - (outXs' ++ [v]).length * 8) ⋆
                                (MultiHeapInv rt regs1 (AllocMap.insert live lp1 lcap) ⋆
                                 lkRtMetaMem rt rm ⋆ (lkNatPairViewMem a b va vb ⋆ R))) m3 := by
                              change (array64 mdM lsM ⋆
                                  array64 (lp1 + (msM.setWidth 64 + 1#64) <<< (3 : BitVec 64))
                                    [v] ⋆ array64 lp1 outXs' ⋆ _) m3 at hm3
                              rw [hnm1Shl3] at hm3
                              have hm3c := hclose (m' := m3)
                                (G := MultiHeapInv rt regs1 (AllocMap.insert live lp1 lcap) ⋆
                                  lkRtMetaMem rt rm ⋆ array64 lp1 outXs' ⋆
                                  array64 (lp1 + BitVec.ofNat 64 ((lsM.length + 1) * 8)) [v] ⋆
                                  region (lp1 + BitVec.ofNat 64 ((lsM.length + 2) * 8))
                                    (lcap - (lsM.length + 2) * 8) ⋆ R) (by framecalc using hm3)
                              rw [array64_append, houtLenEq,
                                show BitVec.ofNat 64 (8 * (lsM.length + 1)) =
                                  BitVec.ofNat 64 ((lsM.length + 1) * 8) by rw [Nat.mul_comm],
                                List.length_append, List.length_singleton, houtLenEq]
                              framecalc using hm3c
                            exact lk_shrink_finish_wp (outXs := outXs' ++ [v])
                              hFinish hgeom1 hlpNe hlpMod hlpNone
                              (by simp [houtLenEq]; omega) hlenMax
                              (by simp [houtLenEq]; exact hlcapGe) hlcapLe
                              (by rw [List.take_append_of_le_length (by omega)]; exact hvalOut)
                              hjoin (fun p m' hout => hQ p m' hout (fun _ => hlenMax))

private theorem lk_nat_mul_mpz_alias_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hMulSqr : Γ.Has "bn_mul" bnMulSqrSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    (rt pool a : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
    (aVal : Nat) (msA : BitVec 32) (mdA : BitVec 64) (lsA : List (BitVec 64)) (R : Mem 64 → Prop)
    (hwfA : lkNatViewWf a aVal (some (msA, mdA, lsA)))
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      lkNatPairViewMem a a (some (msA, mdA, lsA)) (some (msA, mdA, lsA)) ⋆ R) m)
    (hmA : (cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
    (hQ : ∀ p m',
      LkNatOut rt regs live rm (aVal * aVal) p
        (lkNatPairViewMem a a (some (msA, mdA, lsA)) (some (msA, mdA, lsA)) ⋆ R) m' →
      (p ≠ 0#64 → limbLenNat (aVal * aVal) ≤ lkMaxMpzLimbs) → Q (p, ()) m') :
    Func.wp Γ lk_nat_mul.body (rt, pool, a, a, ()) m Q X := by
  dsimp only [Func.wp, lk_nat_mul, lk_nat_mul_body]
  obtain ⟨haGt, haSc, _, hszA, hposA, _, hvalA⟩ := hwfA
  have hnotSmall : ¬ aVal * aVal ≤ lkMaxSmallNat := by
    have : aVal ≤ aVal * aVal := Nat.le_mul_of_pos_right _ (by unfold lkMaxSmallNat at haGt; omega)
    omega
  have haEv := and_one_eq_zero_of_not_scalar haSc
  have hna64 := bv32_zext64_toNat hszA
  have hnaNe0 : msA.setWidth 64 ≠ 0#64 := fun hz => by
    have := congrArg BitVec.toNat hz; rw [hna64] at this; change lsA.length = 0 at this; omega
  have hcloseAl : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
      (cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ G) m' →
      (lkNatPairViewMem a a (some (msA, mdA, lsA)) (some (msA, mdA, lsA)) ⋆ G) m' :=
    fun hm' => sep_mono (P := lkNatViewMem a (some (msA, mdA, lsA)))
      (fun _ h => Or.inl ⟨rfl, rfl, h⟩) (sep_cast hm' (by dsimp only [lkNatViewMem]))
  sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun _ m0 => m0 = m) (fun _ _ m0 hm0 => ?_)
        (fun J0 hJ0 => by sym => fsteps; tactic => rfl)
      subst m0
      by_cases hsumBig : lkMaxMpzLimbs < lsA.length + lsA.length
      · have hoom : LkNatOut rt regs live rm (aVal * aVal) 0#64
            (lkNatPairViewMem a a (some (msA, mdA, lsA)) (some (msA, mdA, lsA)) ⋆ R) m := by
          unfold LkNatOut; simp only [hnotSmall, ↓reduceIte]
          exact Or.inl ⟨trivial, regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
        by_cases h1 : 0x0FFFFFFF < lsA.length
        · have h1Bv : (0x0FFFFFFF#64 : BitVec 64).ult (msA.setWidth 64) = true := by
            unfold BitVec.ult; rw [hna64]; simp [h1]
          sym =>
            fsteps
            · ftactic => exact hoom
            · ftactic => intro h; exact absurd rfl h
        · have h1Bv : (0x0FFFFFFF#64 : BitVec 64).ult (msA.setWidth 64) = false := by
            unfold BitVec.ult; rw [hna64]; simp [h1]
          have hadd : (msA.setWidth 64 + msA.setWidth 64).toNat = lsA.length + lsA.length := by
            rw [BitVec.toNat_add, hna64, Nat.mod_eq_of_lt (by omega)]
          have h2Bv : (0x0FFFFFFF#64 : BitVec 64).ult (msA.setWidth 64 + msA.setWidth 64) =
              true := by
            unfold BitVec.ult; rw [hadd]; unfold lkMaxMpzLimbs at hsumBig; simp [hsumBig]
          sym =>
            fsteps
            · ftactic => exact hoom
            · ftactic => intro h; exact absurd rfl h
      · have hsumLe : lsA.length + lsA.length ≤ lkMaxMpzLimbs := by omega
        have haddToNat : (msA.setWidth 64 + msA.setWidth 64).toNat = lsA.length + lsA.length := by
          rw [BitVec.toNat_add, hna64, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hsumLe; omega)]
        have hshl3 := bv64_shl3_toNat haddToNat (by unfold lkMaxMpzLimbs at hsumLe; omega)
        have hprodBound : limbLenNat (aVal * aVal) ≤ lsA.length + lsA.length :=
          limbLenNat_mul_le (hvalA ▸ limbsVal_lt_pow lsA) (hvalA ▸ limbsVal_lt_pow lsA)
        have hlenMax : limbLenNat (aVal * aVal) ≤ lkMaxMpzLimbs := Nat.le_trans hprodBound hsumLe
        have hnotGtA : (0x0FFFFFFF#64 : BitVec 64).ult (msA.setWidth 64) = false := by
          unfold BitVec.ult; rw [hna64]; unfold lkMaxMpzLimbs at hsumLe
          simp [show ¬ 0x0FFFFFFF < lsA.length by omega]
        have hnotGtSum :
            (0x0FFFFFFF#64 : BitVec 64).ult (msA.setWidth 64 + msA.setWidth 64) = false := by
          unfold BitVec.ult; rw [haddToNat]; unfold lkMaxMpzLimbs at hsumLe
          simp [show ¬ 0x0FFFFFFF < lsA.length + lsA.length by omega]
        sym => fsteps_nogrp; ftactic =>
            refine wp_call_spec hMalloc ?_; dsimp only [vals, Arg.val]
            refine ⟨regs, live, lkRtMetaMem rt rm ⋆ cell (t := i32) (a + 12#64) msA ⋆
              cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ R, by framecalc using hmA, ?_⟩
            rintro lp m1 (⟨rfl, _, hm1⟩ |
              ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
            · sym =>
                fsteps
                · ftactic =>
                    unfold LkNatOut; simp only [hnotSmall, ↓reduceIte]
                    have hm1' := hcloseAl (m' := m1)
                      (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)
                      (by framecalc using hm1)
                    exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, sep_cast hm1' (by ac_rfl)⟩
                · ftactic => intro h; exact absurd rfl h
            · change ((msA.setWidth 64 + msA.setWidth 64) <<< (3 : BitVec 64)).toNat ≤ lcap
                at hlcapGe
              rw [hshl3] at hlcapGe
              have hlcapLe : lcap ≤ 2 ^ 64 := by omega
              obtain ⟨dstXs, hdstLen, hm1a⟩ := region_split_array64 (p := lp)
                (n := lsA.length + lsA.length) (cap := lcap)
                (R := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆
                  cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ R)
                hlcapGe hlcapLe (sep_cast hm1 (by ac_rfl))
              clear hm1 hmA
              sym => fsteps_nogrp; ftactic =>
                  refine wp_call_spec hMulSqr ?_; dsimp only [vals, Arg.val]
                  have htakeA : limbsVal (lsA.take (msA.setWidth 64).toNat) = aVal := by
                    rw [hna64, List.take_length, hvalA]
                  refine ⟨rfl, rfl, lsA, dstXs,
                    region (lp + BitVec.ofNat 64 ((lsA.length + lsA.length) * 8))
                      (lcap - (lsA.length + lsA.length) * 8) ⋆
                    MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆
                    cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆ R,
                    by rw [hna64]; exact Nat.le_refl _, by rw [hna64, hdstLen]; exact Nat.le_refl _,
                    by rw [hna64]; unfold lkMaxMpzLimbs at hsumLe; omega,
                    by framecalc using hm1a, ?_⟩
                  intro outXs' m2 houtLen htnLeOut hvalOut hm2
                  rw [htakeA] at htnLeOut hvalOut ⊢
                  have houtLenEq : outXs'.length = lsA.length + lsA.length := houtLen.trans hdstLen
                  have hm2c := hcloseAl (m' := m2)
                    (G := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                      lkRtMetaMem rt rm ⋆ array64 lp outXs' ⋆
                      region (lp + BitVec.ofNat 64 ((lsA.length + lsA.length) * 8))
                        (lcap - (lsA.length + lsA.length) * 8) ⋆ R) (by framecalc using hm2)
                  exact lk_shrink_finish_wp hFinish hgeom1 hlpNe hlpMod hlpNone
                    (by omega) hlenMax (by rw [houtLenEq]; exact hlcapGe) hlcapLe hvalOut
                    (by rw [houtLenEq]; framecalc using hm2c)
                    (fun p m' hout => hQ p m' hout (fun _ => hlenMax))

private theorem lk_nat_mul_mpz_disj_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    (rt pool a b : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
    (aVal bVal : Nat) (msA msB : BitVec 32) (mdA mdB : BitVec 64)
    (lsA lsB : List (BitVec 64)) (R : Mem 64 → Prop)
    (hwfA : lkNatViewWf a aVal (some (msA, mdA, lsA)))
    (hwfB : lkNatViewWf b bVal (some (msB, mdB, lsB)))
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
      lkNatPairViewMem a b (some (msA, mdA, lsA)) (some (msB, mdB, lsB)) ⋆ R) m)
    (hmAB : (cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆
      cell (t := i32) (b + 12#64) msB ⋆ cell64 (b + 16#64) mdB ⋆ array64 mdB lsB ⋆
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
    (hQ : ∀ p m',
      LkNatOut rt regs live rm (aVal * bVal) p
        (lkNatPairViewMem a b (some (msA, mdA, lsA)) (some (msB, mdB, lsB)) ⋆ R) m' →
      (p ≠ 0#64 → limbLenNat (aVal * bVal) ≤ lkMaxMpzLimbs) → Q (p, ()) m') :
    Func.wp Γ lk_nat_mul.body (rt, pool, a, b, ()) m Q X := by
  dsimp only [Func.wp, lk_nat_mul, lk_nat_mul_body]
  obtain ⟨haGt, haSc, _, hszA, hposA, _, hvalA⟩ := hwfA
  obtain ⟨hbGt, hbSc, _, hszB, hposB, _, hvalB⟩ := hwfB
  have hnotSmall : ¬ aVal * bVal ≤ lkMaxSmallNat := by
    have : aVal ≤ aVal * bVal := Nat.le_mul_of_pos_right _ (by unfold lkMaxSmallNat at hbGt; omega)
    omega
  have haEv := and_one_eq_zero_of_not_scalar haSc
  have hbEv := and_one_eq_zero_of_not_scalar hbSc
  have hna64 := bv32_zext64_toNat hszA
  have hnb64 := bv32_zext64_toNat hszB
  have hnaNe0 : msA.setWidth 64 ≠ 0#64 := fun hz => by
    have := congrArg BitVec.toNat hz; rw [hna64] at this; change lsA.length = 0 at this; omega
  have hnbNe0 : msB.setWidth 64 ≠ 0#64 := fun hz => by
    have := congrArg BitVec.toNat hz; rw [hnb64] at this; change lsB.length = 0 at this; omega
  have hcloseAB : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
      (cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆
       cell (t := i32) (b + 12#64) msB ⋆ cell64 (b + 16#64) mdB ⋆ array64 mdB lsB ⋆ G) m' →
      (lkNatPairViewMem a b (some (msA, mdA, lsA)) (some (msB, mdB, lsB)) ⋆ G) m' :=
    fun hm' => sep_mono (P := lkNatViewMem a (some (msA, mdA, lsA)) ⋆
        lkNatViewMem b (some (msB, mdB, lsB))) (fun _ h => Or.inr h)
      (sep_cast hm' (by dsimp only [lkNatViewMem]; ac_rfl))
  sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun _ m0 => m0 = m) (fun _ _ m0 hm0 => ?_)
        (fun J0 hJ0 => by sym => fsteps; tactic => rfl)
      subst m0
      by_cases hsumBig : lkMaxMpzLimbs < lsA.length + lsB.length
      · have hoom : LkNatOut rt regs live rm (aVal * bVal) 0#64
            (lkNatPairViewMem a b (some (msA, mdA, lsA)) (some (msB, mdB, lsB)) ⋆ R) m := by
          unfold LkNatOut; simp only [hnotSmall, ↓reduceIte]
          exact Or.inl ⟨trivial, regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
        by_cases h1 : 0x0FFFFFFF < lsA.length
        · have h1Bv : (0x0FFFFFFF#64 : BitVec 64).ult (msA.setWidth 64) = true := by
            unfold BitVec.ult; rw [hna64]; simp [h1]
          sym =>
            fsteps
            · ftactic => exact hoom
            · ftactic => intro h; exact absurd rfl h
        · have h1Bv : (0x0FFFFFFF#64 : BitVec 64).ult (msA.setWidth 64) = false := by
            unfold BitVec.ult; rw [hna64]; simp [h1]
          by_cases h2 : 0x0FFFFFFF < lsB.length
          · have h2Bv : (0x0FFFFFFF#64 : BitVec 64).ult (msB.setWidth 64) = true := by
              unfold BitVec.ult; rw [hnb64]; simp [h2]
            sym =>
              fsteps
              · ftactic => exact hoom
              · ftactic => intro h; exact absurd rfl h
          · have h2Bv : (0x0FFFFFFF#64 : BitVec 64).ult (msB.setWidth 64) = false := by
              unfold BitVec.ult; rw [hnb64]; simp [h2]
            have hadd : (msA.setWidth 64 + msB.setWidth 64).toNat = lsA.length + lsB.length := by
              rw [BitVec.toNat_add, hna64, hnb64, Nat.mod_eq_of_lt (by omega)]
            have h3Bv : (0x0FFFFFFF#64 : BitVec 64).ult (msA.setWidth 64 + msB.setWidth 64) =
                true := by
              unfold BitVec.ult; rw [hadd]; unfold lkMaxMpzLimbs at hsumBig; simp [hsumBig]
            sym =>
              fsteps
              · ftactic => exact hoom
              · ftactic => intro h; exact absurd rfl h
      · have hsumLe : lsA.length + lsB.length ≤ lkMaxMpzLimbs := by omega
        have haddToNat : (msA.setWidth 64 + msB.setWidth 64).toNat = lsA.length + lsB.length := by
          rw [BitVec.toNat_add, hna64, hnb64,
            Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hsumLe; omega)]
        have hshl3 := bv64_shl3_toNat haddToNat (by unfold lkMaxMpzLimbs at hsumLe; omega)
        have hprodBound : limbLenNat (aVal * bVal) ≤ lsA.length + lsB.length :=
          limbLenNat_mul_le (hvalA ▸ limbsVal_lt_pow lsA) (hvalB ▸ limbsVal_lt_pow lsB)
        have hlenMax : limbLenNat (aVal * bVal) ≤ lkMaxMpzLimbs := Nat.le_trans hprodBound hsumLe
        have hnotGtA : (0x0FFFFFFF#64 : BitVec 64).ult (msA.setWidth 64) = false := by
          unfold BitVec.ult; rw [hna64]; unfold lkMaxMpzLimbs at hsumLe
          simp [show ¬ 0x0FFFFFFF < lsA.length by omega]
        have hnotGtB : (0x0FFFFFFF#64 : BitVec 64).ult (msB.setWidth 64) = false := by
          unfold BitVec.ult; rw [hnb64]; unfold lkMaxMpzLimbs at hsumLe
          simp [show ¬ 0x0FFFFFFF < lsB.length by omega]
        have hnotGtSum :
            (0x0FFFFFFF#64 : BitVec 64).ult (msA.setWidth 64 + msB.setWidth 64) = false := by
          unfold BitVec.ult; rw [haddToNat]; unfold lkMaxMpzLimbs at hsumLe
          simp [show ¬ 0x0FFFFFFF < lsA.length + lsB.length by omega]
        sym => fsteps_nogrp; ftactic =>
            refine wp_call_spec hMalloc ?_; dsimp only [vals, Arg.val]
            refine ⟨regs, live, lkRtMetaMem rt rm ⋆ cell (t := i32) (a + 12#64) msA ⋆
              cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ cell (t := i32) (b + 12#64) msB ⋆
              cell64 (b + 16#64) mdB ⋆ array64 mdB lsB ⋆ R, by framecalc using hmAB, ?_⟩
            rintro lp m1 (⟨rfl, _, hm1⟩ |
              ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
            · sym =>
                fsteps
                · ftactic =>
                    unfold LkNatOut; simp only [hnotSmall, ↓reduceIte]
                    have hm1' := hcloseAB (m' := m1)
                      (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)
                      (by framecalc using hm1)
                    exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, sep_cast hm1' (by ac_rfl)⟩
                · ftactic => intro h; exact absurd rfl h
            · change ((msA.setWidth 64 + msB.setWidth 64) <<< (3 : BitVec 64)).toNat ≤ lcap
                at hlcapGe
              rw [hshl3] at hlcapGe
              have hlcapLe : lcap ≤ 2 ^ 64 := by omega
              obtain ⟨dstXs, hdstLen, hm1a⟩ := region_split_array64 (p := lp)
                (n := lsA.length + lsB.length) (cap := lcap)
                (R := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆
                  cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆
                  cell (t := i32) (b + 12#64) msB ⋆ cell64 (b + 16#64) mdB ⋆ array64 mdB lsB ⋆ R)
                hlcapGe hlcapLe (sep_cast hm1 (by ac_rfl))
              clear hm1 hmAB
              sym => fsteps_nogrp; ftactic =>
                  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
                  have htakeA : limbsVal (lsA.take (msA.setWidth 64).toNat) = aVal := by
                    rw [hna64, List.take_length, hvalA]
                  have htakeB : limbsVal (lsB.take (msB.setWidth 64).toNat) = bVal := by
                    rw [hnb64, List.take_length, hvalB]
                  refine ⟨lsA, lsB, dstXs,
                    region (lp + BitVec.ofNat 64 ((lsA.length + lsB.length) * 8))
                      (lcap - (lsA.length + lsB.length) * 8) ⋆
                    MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆
                    cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆
                    cell (t := i32) (b + 12#64) msB ⋆ cell64 (b + 16#64) mdB ⋆ R,
                    by rw [hna64]; exact Nat.le_refl _, by rw [hnb64]; exact Nat.le_refl _,
                    by rw [hna64, hnb64, hdstLen]; exact Nat.le_refl _,
                    by rw [hna64, hnb64]; unfold lkMaxMpzLimbs at hsumLe; omega,
                    by framecalc using hm1a, ?_⟩
                  intro outXs' m2 houtLen htnLeOut hvalOut hm2
                  rw [htakeA, htakeB] at htnLeOut hvalOut ⊢
                  have houtLenEq : outXs'.length = lsA.length + lsB.length := houtLen.trans hdstLen
                  have hm2c := hcloseAB (m' := m2)
                    (G := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                      lkRtMetaMem rt rm ⋆ array64 lp outXs' ⋆
                      region (lp + BitVec.ofNat 64 ((lsA.length + lsB.length) * 8))
                        (lcap - (lsA.length + lsB.length) * 8) ⋆ R) (by framecalc using hm2)
                  exact lk_shrink_finish_wp hFinish hgeom1 hlpNe hlpMod hlpNone
                    (by omega) hlenMax (by rw [houtLenEq]; exact hlcapGe) hlcapLe hvalOut
                    (by rw [houtLenEq]; framecalc using hm2c)
                    (fun p m' hout => hQ p m' hout (fun _ => hlenMax))

public section

theorem lk_nat_mul_wp (Γ : Env)
    (hAllocU64 : Γ.Has "lk_alloc_mpz_u64" lkAllocMpzU64Spec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hMul : Γ.Has "bn_mul" bnMulSpec) (hMulSqr : Γ.Has "bn_mul" bnMulSqrSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec) :
    ∀ xs m Q X, lkNatMulSpec xs m Q X → Func.wp Γ lk_nat_mul.body xs m Q X := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, bVal, va, vb, R, hwfA, hwfB, hm, hQ⟩
  rcases va with _ | ⟨msA, mdA, lsA⟩ <;> rcases vb with _ | ⟨msB, mdB, lsB⟩
  · exact lk_nat_mul_sc_sc_wp Γ hAllocU64 hMalloc hFinish rt pool a b m Q X regs live rm
      aVal bVal R hwfA hwfB hm hQ
  · obtain ⟨ha, haSc, haU⟩ := lkNatView_scalar_props hwfA
    obtain ⟨hbGt, hbSc, _, hszB, hposB, _, hvalB⟩ := hwfB
    have haOdd : (a &&& 1#64) ≠ 0#64 := bne_iff_ne.mp haSc
    have hbEv := and_one_eq_zero_of_not_scalar hbSc
    have hmB : (cell (t := i32) (b + 12#64) msB ⋆ cell64 (b + 16#64) mdB ⋆ array64 mdB lsB ⋆
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m := by
      rcases sep_or_l.mp (sep_cast hm (by ac_rfl) : (lkNatPairViewMem a b none
          (some (msB, mdB, lsB)) ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
        with hAl | hDj
      · rw [sep_pure_l, sep_pure_l] at hAl; exact absurd hAl.2.1 (by simp)
      · dsimp only [lkNatViewMem] at hDj; rw [emp_sep] at hDj; exact sep_cast hDj (by ac_rfl)
    exact lk_nat_mul_mixed_body_wp Γ hMalloc hMul hFinish rt pool a b b (a >>> (1 : BitVec 64))
      m Q X regs live rm aVal bVal bVal aVal none (some (msB, mdB, lsB)) msB mdB lsB R
      hbGt ha (bv64_shr1_toNat haU) (Nat.mul_comm _ _) hszB hposB hvalB hmB
      (fun {G m'} hB => sep_mono (P := lkNatViewMem a none ⋆ lkNatViewMem b (some (msB, mdB, lsB)))
        (fun _ h => Or.inr h)
        (by dsimp only [lkNatViewMem]; rw [emp_sep]; exact sep_cast hB (by ac_rfl)))
      hQ (by rw [hbEv, BitVec.or_zero]; exact haOdd) (fun h => h.2 hbEv)
      (by simp [haOdd]) (by simp [haOdd])
  · obtain ⟨hb, hbSc, hbU⟩ := lkNatView_scalar_props hwfB
    obtain ⟨haGt, haSc, _, hszA, hposA, _, hvalA⟩ := hwfA
    have hbOdd : (b &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hbSc
    have haEv := and_one_eq_zero_of_not_scalar haSc
    have hmA : (cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m := by
      rcases sep_or_l.mp (sep_cast hm (by ac_rfl) : (lkNatPairViewMem a b (some (msA, mdA, lsA))
          none ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m) with hAl | hDj
      · rw [sep_pure_l, sep_pure_l] at hAl; exact absurd hAl.2.1 (by simp)
      · dsimp only [lkNatViewMem] at hDj; rw [sep_emp] at hDj; exact sep_cast hDj (by ac_rfl)
    exact lk_nat_mul_mixed_body_wp Γ hMalloc hMul hFinish rt pool a b a (b >>> (1 : BitVec 64))
      m Q X regs live rm aVal bVal aVal bVal (some (msA, mdA, lsA)) none msA mdA lsA R
      haGt hb (bv64_shr1_toNat hbU) rfl hszA hposA hvalA hmA
      (fun {G m'} hA => sep_mono (P := lkNatViewMem a (some (msA, mdA, lsA)) ⋆ lkNatViewMem b none)
        (fun _ h => Or.inr h)
        (by dsimp only [lkNatViewMem]; rw [sep_emp]; exact sep_cast hA (by ac_rfl)))
      hQ (by rw [haEv, BitVec.zero_or]; exact hbOdd) (fun h => h.1 haEv)
      (by simp [haEv]) (by simp [haEv])
  · rcases sep_or_l.mp (sep_cast hm (by ac_rfl) : (lkNatPairViewMem a b (some (msA, mdA, lsA))
        (some (msB, mdB, lsB)) ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
      with hAl | hDj
    · rw [sep_pure_l, sep_pure_l] at hAl; obtain ⟨rfl, hveq, hmA0⟩ := hAl; cases hveq
      have hveqVal : aVal = bVal := by rw [← hwfA.2.2.2.2.2.2, ← hwfB.2.2.2.2.2.2]
      subst hveqVal; dsimp only [lkNatViewMem] at hmA0
      exact lk_nat_mul_mpz_alias_wp Γ hMalloc hMulSqr hFinish rt pool a m Q X regs live rm
        aVal msA mdA lsA R hwfA hm (sep_cast hmA0 (by ac_rfl)) hQ
    · dsimp only [lkNatViewMem] at hDj
      exact lk_nat_mul_mpz_disj_wp Γ hMalloc hMul hFinish rt pool a b m Q X regs live rm
        aVal bVal msA msB mdA mdB lsA lsB R hwfA hwfB hm (sep_cast hDj (by ac_rfl)) hQ

end

/-! ## 5. Two-Zone `LkMpz` Lifting & WP Proof: `lk_nat_pow` -/

private theorem slabStride_le_2048 (sc : Nat) : slabStride sc ≤ 2048 := by
  unfold slabStride; repeat (split <;> try omega)

private theorem heapState_liveAt_cap_le {st : HeapState} {p : BitVec 64} {c : Nat}
    (hlive : st.liveAt p = some c) : c ≤ 2 ^ 64 := by
  unfold HeapState.liveAt at hlive; split at hlive
  · cases hpm : st.pages[(p.toNat - st.dataBase.toNat) >>> pageShift]? with
    | none => simp [hpm] at hlive
    | some pm =>
      simp only [hpm] at hlive; split at hlive
      · simp only [Option.some.injEq] at hlive; subst hlive
        have := pm.run_pages.isLt; unfold pageSize; omega
      · split at hlive
        · split at hlive
          · simp only [Option.some.injEq] at hlive; subst hlive
            have := slabStride_le_2048 pm.sc_or_ord.toNat; omega
          · simp at hlive
        · simp at hlive
  · simp at hlive

private theorem multiHeapInv_live_cap_le {mh : BitVec 64} {regs : List RegionEntry}
    {live : AllocMap} {m : Mem 64} {p : BitVec 64} {c : Nat}
    (hm : MultiHeapInv mh regs live m) (hlive : live p = some c) : c ≤ 2 ^ 64 := by
  obtain ⟨st, _, rfl, hliveEq, hmM⟩ := hm; rw [← hliveEq] at hlive; unfold mheapMem at hmM
  rcases sep_iff.mp hmM with ⟨_, mr, _, _, _, hmr⟩
  have hgo : ∀ rs mr, multiLive rs p = some c → regionsMem rs mr → c ≤ 2 ^ 64 := by
    intro rs; induction rs with
    | nil => intro _ h _; simp [multiLive, AllocMap.empty] at h
    | cons r rs ih =>
      intro mr h hrm; simp only [multiLive] at h
      rcases sep_iff.mp hrm with ⟨_, m2, _, _, hAlloc, hRest⟩
      cases hrl : r.live p with
      | some c' =>
        rw [hrl, Option.some.injEq] at h; subst h
        obtain ⟨_, _, hliveAt, _⟩ := hAlloc; exact heapState_liveAt_cap_le (hliveAt.symm ▸ hrl)
      | none => rw [hrl] at h; exact ih m2 h hRest
  exact hgo st.regs mr hlive hmr

private def LkLocalOpt (H0 : LkHeapMap) (H_persist : LkPersistMap)
    (p : BitVec 64) (val : Nat) (o : Option LkHeapObj) : Prop :=
  if val ≤ lkMaxSmallNat then p = lkBox (BitVec.ofNat 64 val) ∧ o = none
  else ∃ eo : LkHeapObj, o = some eo ∧ p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    H0 p = none ∧ H_persist p = none ∧ eo.hdr = lkMkMpzHdr ∧
    ∃ (ma ms : BitVec 32) (md : BitVec 64) (ls : List (BitVec 64)) (lc : Nat),
      eo.pay = .mpz ma ms md ls lc ∧ md ≠ 0#64 ∧ ms.toNat = ls.length ∧
      0 < ls.length ∧ ls[ls.length - 1]! ≠ 0#64 ∧ limbsVal ls = val

private def lkOptIns (H : LkHeapMap) (p : BitVec 64) : Option LkHeapObj → LkHeapMap
  | none => H | some eo => H.insert p eo

private theorem lkOptIns_comm {H : LkHeapMap} {p q : BitVec 64} {op oq : Option LkHeapObj}
    (hne : op.isSome → oq.isSome → p ≠ q) :
    lkOptIns (lkOptIns H p op) q oq = lkOptIns (lkOptIns H q oq) p op := by
  cases op <;> cases oq <;> try rfl
  funext r; by_cases hrq : r = q
  · subst hrq; simp [lkOptIns, LkHeapMap.insert, Ne.symm (hne rfl rfl)]
  · by_cases hrp : r = p
    · subst hrp; simp [lkOptIns, LkHeapMap.insert, hne rfl rfl]
    · simp [lkOptIns, LkHeapMap.insert, hrq, hrp]

private theorem lkOptIns_rot3 {H : LkHeapMap} {p q r : BitVec 64} {op oq or_ : Option LkHeapObj}
    (hpq : op.isSome → oq.isSome → p ≠ q) (hpr : op.isSome → or_.isSome → p ≠ r)
    (hqr : oq.isSome → or_.isSome → q ≠ r) :
    lkOptIns (lkOptIns (lkOptIns H p op) q oq) r or_ =
    lkOptIns (lkOptIns (lkOptIns H r or_) q oq) p op :=
  (lkOptIns_comm hqr).trans ((congrArg (fun h => lkOptIns h q oq) (lkOptIns_comm hpr)).trans
    (lkOptIns_comm hpq))

private theorem lkOptIns_ne_none {H : LkHeapMap} {p q : BitVec 64} {o : Option LkHeapObj}
    (hne : o.isSome → p ≠ q) : lkOptIns H q o p = none ↔ H p = none := by
  cases o with
  | none => rfl
  | some eo => dsimp only [lkOptIns]; rw [lkHeapMap_insert_ne _ (hne rfl)]

private theorem lkOptIns_ne_of_fresh {H : LkHeapMap} {p q : BitVec 64} {op oq : Option LkHeapObj}
    (h : oq.isSome → lkOptIns H p op q = none) : op.isSome → oq.isSome → p ≠ q :=
  fun h1 h2 heq => by
    subst heq; have hfn := h h2
    cases op with | none => simp at h1 | some _ => simp [lkOptIns, lkHeapMap_insert_self] at hfn

private theorem lkDen_box_iff {H : LkHeapMap} {o : BitVec 64} {n k : Nat}
    (hSc : ∀ p e, H p = some e → isTaggedScalar p = false) (hk : k ≤ lkMaxSmallNat)
    (hd : LkNatDenotes H o n) : o = lkBox (BitVec.ofNat 64 k) ↔ n = k := by
  rcases hd with ⟨hle, rfl⟩ | ⟨hgt, e, _, _, _, _, _, hH, _⟩
  · refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have hu := congrArg (fun x => (lkUnbox x).toNat) h
    have h1 : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle; omega)]
    have h2 : (BitVec.ofNat 64 k).toNat = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hk; omega)]
    rw [lkBox_unbox_small _ (by rw [h1]; exact hle), lkBox_unbox_small _ (by rw [h2]; exact hk),
      h1, h2] at hu; exact hu
  · exact ⟨fun h => by rw [h] at hH
                       exact absurd ((isTaggedScalar_lkBox _).symm.trans (hSc _ e hH)) (by decide),
           fun h => by omega⟩

private theorem lkLocalOpt_fresh {H0 : LkHeapMap} {H_persist : LkPersistMap}
    {p : BitVec 64} {val : Nat} {o : Option LkHeapObj}
    (hloc : LkLocalOpt H0 H_persist p val o) (hs : o.isSome) : H0 p = none := by
  unfold LkLocalOpt at hloc; split at hloc
  · rw [hloc.2] at hs; simp at hs
  · obtain ⟨_, _, _, _, hnone, _⟩ := hloc; exact hnone

private theorem lkLocalOpt_mono {H1 H2 : LkHeapMap} {H_persist : LkPersistMap}
    {p : BitVec 64} {val : Nat} {o : Option LkHeapObj}
    (hloc : LkLocalOpt H1 H_persist p val o) (hH : o.isSome → H1 p = none → H2 p = none) :
    LkLocalOpt H2 H_persist p val o := by
  unfold LkLocalOpt at hloc ⊢; split
  · rename_i hs; simp only [hs, ↓reduceIte] at hloc; exact hloc
  · rename_i hs; simp only [hs, ↓reduceIte] at hloc
    obtain ⟨eo, h1, h2, h3, h4, h5⟩ := hloc; exact ⟨eo, h1, h2, h3, hH (by rw [h1]; rfl) h4, h5⟩

private theorem lkNatOut_mono {rt p : BitVec 64} {regs : List RegionEntry} {live : AllocMap}
    {rm : LkRtMeta} {val : Nat} {R1 R2 : Mem 64 → Prop} {m' : Mem 64}
    (hR : ∀ m0, R1 m0 → R2 m0) (h : LkNatOut rt regs live rm val p R1 m') :
    LkNatOut rt regs live rm val p R2 m' := by
  unfold LkNatOut at h ⊢; by_cases hs : val ≤ lkMaxSmallNat
  · simp only [hs, ↓reduceIte] at h ⊢; obtain ⟨hp, regs', hgeom, hm⟩ := h
    exact ⟨hp, regs', hgeom, sep_mono_r hR hm⟩
  · simp only [hs, ↓reduceIte] at h ⊢
    rcases h with ⟨hp, regs', hgeom, hm⟩ | ⟨r', lp, ls, lc, zc, hg, h1, h2, h3, h4, h5, h6, h7,
      h8, h9, h10, h11, h12, h13, h14, hm⟩
    · exact Or.inl ⟨hp, regs', hgeom, sep_mono_r hR hm⟩
    · exact Or.inr ⟨r', lp, ls, lc, zc, hg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
        h13, h14, sep_mono_r hR hm⟩

private theorem lkLocalOpt_denotes {H0 H : LkHeapMap} {H_persist : LkPersistMap}
    {p : BitVec 64} {val : Nat} {o : Option LkHeapObj}
    (hloc : LkLocalOpt H0 H_persist p val o) (hH : ∀ eo, o = some eo → H p = some eo) :
    LkNatDenotes H p val := by
  unfold LkLocalOpt at hloc; by_cases hs : val ≤ lkMaxSmallNat
  · simp only [hs, ↓reduceIte] at hloc; exact Or.inl ⟨hs, hloc.1⟩
  · simp only [hs, ↓reduceIte] at hloc
    obtain ⟨eo, rfl, _, _, _, _, hhdr, ma, ms, md, ls, lc, hpay, hmd, hsz, hpos, htop, hval⟩ := hloc
    exact Or.inr ⟨by omega, eo, ma, ms, md, ls, lc, hH eo rfl, by rw [hhdr]; rfl,
      hpay, hmd, hsz, hpos, htop, hval⟩

private theorem lkTwoZone_unpack_core {rt : BitVec 64} {H : LkHeapMap} {H_persist : LkPersistMap}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (LkTwoZoneInv rt H H_persist ⋆ F) m) :
    (∀ p, H p = none ∨ H_persist p = none) ∧ LkHasDelCap rt 0 m ∧
    ∃ w : LkZoneCoreData rt H [] LkHeapMap.empty 0 AllocMap.empty 0,
      (w.mem ⋆ LkPersistMem H_persist ⋆ F) m := by
  rcases sep_pure_l.mp hm with ⟨hdisj, hm1⟩
  have hmH1 : (LkHeapZoneInv rt H [] LkHeapMap.empty ⋆ (LkPersistMem H_persist ⋆ F)) m :=
    sep_cast hm1 (by ac_rfl)
  have hcap0 : LkHasDelCap rt 0 m := by
    rcases sep_iff.mp hmH1 with ⟨mH, mR, hmu, hd, ⟨regs, live, rm, addrs, dsRest, dsCapBytes,
      _, _, _, _, _, _, _, _, _, _, _, _, hmH⟩, hMR⟩
    exact ⟨_, lkRtMetaMem_load_delCap (sep_cast (sep_iff.mpr ⟨mH, mR, hmu, hd, hmH, hMR⟩)
      (by ac_rfl) : (lkRtMetaMem rt rm ⋆ (MultiHeapInv rt regs live ⋆
        lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
        lkHeapObjsMem LkHeapMap.empty [] ⋆ (LkPersistMem H_persist ⋆ F))) m), Nat.zero_le _⟩
  obtain ⟨w, hmW⟩ := lkZoneCore_unpack (lkHeapZoneInv_to_core hmH1 hcap0)
  exact ⟨hdisj, hcap0, w, sep_cast hmW (by ac_rfl)⟩

private theorem lkNatOut_to_twoZone {rt p : BitVec 64} {H : LkHeapMap} {H_persist : LkPersistMap}
    {resVal : Nat} {F : Mem 64 → Prop} {m' : Mem 64}
    (hdisj : ∀ q, H q = none ∨ H_persist q = none)
    (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 AllocMap.empty 0)
    (hout : LkNatOut rt w.regs w.live w.rm resVal p
      (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F) m')
    (hlenMax : p ≠ 0#64 → limbLenNat resVal ≤ lkMaxMpzLimbs) :
    (p = 0#64 ∧ (LkTwoZoneInv rt H H_persist ⋆ F) m') ∨
    (∃ o : Option LkHeapObj, p ≠ 0#64 ∧ LkLocalOpt H H_persist p resVal o ∧
      (LkTwoZoneInv rt (lkOptIns H p o) H_persist ⋆ F) m') := by
  unfold LkNatOut at hout
  by_cases hs : resVal ≤ lkMaxSmallNat
  · simp only [hs, ↓reduceIte] at hout
    obtain ⟨hp, regs', _, hm'⟩ := hout
    have hpNe : p ≠ 0#64 := by
      rw [hp]; intro hz
      have hsc := isTaggedScalar_lkBox (BitVec.ofNat 64 resVal)
      rw [hz] at hsc; exact absurd hsc (by decide)
    refine Or.inr ⟨none, hpNe, by unfold LkLocalOpt; simp [hs, hp], sep_pure_l.mpr ⟨hdisj, ?_⟩⟩
    exact sep_cast (lkCore_to_heapZoneInv (lkZoneCore_pack { w with regs := regs' }
      (F := LkPersistMem H_persist ⋆ F) (by dsimp only [LkZoneCoreData.mem]; framecalc using hm')))
      (by ac_rfl)
  · simp only [hs, ↓reduceIte] at hout
    rcases hout with ⟨rfl, regs', _, hm'⟩ |
      ⟨regs', lp, limbs, lcap, zcap, _, hpNe, hpSc, hpMod, hlpNe, hlpNeP, _, hlen, hpos, htop,
       hval, hlc, hzc, hlpNone, hpNone, hm'⟩
    · refine Or.inl ⟨rfl, sep_pure_l.mpr ⟨hdisj, ?_⟩⟩
      exact sep_cast (lkCore_to_heapZoneInv (lkZoneCore_pack { w with regs := regs' }
        (F := LkPersistMem H_persist ⋆ F)
        (by dsimp only [LkZoneCoreData.mem]; framecalc using hm'))) (by ac_rfl)
    · have hlenLeMax : limbs.length ≤ lkMaxMpzLimbs := hlen ▸ hlenMax hpNe
      let live' := AllocMap.insert (AllocMap.insert w.live lp lcap) p zcap
      obtain ⟨_, _, _, _, h123, _⟩ := sep_iff.mp hm'
      obtain ⟨_, _, _, _, h12, _⟩ := sep_iff.mp h123
      obtain ⟨_, _, _, _, hMh1, _⟩ := sep_iff.mp h12
      have hzcapLe := multiHeapInv_live_cap_le hMh1 (AllocMap.insert_self _ p zcap)
      have hlcapLe := multiHeapInv_live_cap_le hMh1
        (by rw [AllocMap.insert_ne _ hlpNeP, AllocMap.insert_self])
      have hpNotAddrs : p ∉ w.addrs := fun hmem => by
        have ⟨_, hc⟩ := (w.liveDom p).mpr (Or.inl hmem); rw [hpNone] at hc; nomatch hc
      have hpHnone : H p = none := by
        cases hHp : H p with
        | none => rfl | some o => exact absurd ((w.domH p).mp ⟨o, hHp⟩) hpNotAddrs
      let eo := LkHeapObj.mk lkMkMpzHdr zcap
        (.mpz (BitVec.ofNat 32 limbs.length) (BitVec.ofNat 32 limbs.length) lp limbs lcap)
      let rm' : LkRtMeta :=
        { w.rm with liveObjs := (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat,
                    liveMpzLimbs := (BitVec.ofNat 64 w.rm.liveMpzLimbs + 1#64).toNat }
      have hpPnone : H_persist p = none := by
        cases hPp : H_persist p with
        | none => rfl
        | some po =>
          have hdisjM : (cell64 p lkMkMpzHdr.toWord ⋆ (LkPersistMem H_persist ⋆
              (MultiHeapInv rt regs' live' ⋆ lkRtMetaMem rt rm' ⋆ eo.pay.atPtr p zcap ⋆
               lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
               lkHeapObjsMem LkHeapMap.empty [] ⋆ F))) m' := by
            unfold LkHeapObj.atPtr at hm'; rw [LeanObjHdr.bytesRep_atPtr_eq_cell64] at hm'
            dsimp only [eo, live', rm'] at hm' ⊢; framecalc using hm'
          exact False.elim (sep_disjoint_mem_ne hdisjM (fun _ => cell64_mem_base)
            (fun _ h => sep_mem_of_left h (fun m2 hp => by
              obtain ⟨_, _, _, _, hmGp, _⟩ := lkPersistMem_open hPp (m := m2) (F := emp)
                (by rwa [sep_emp])
              exact sep_mem_of_left hmGp (fun _ => cell64_mem_base))) rfl)
      have hmsToNat : (BitVec.ofNat 32 limbs.length).toNat = limbs.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenLeMax; omega)]
      have heoWf : eo.pay.Wf eo.hdr eo.cap := by
        refine ⟨rfl, hzc, hzcapLe, fun h => absurd h hlpNe,
          fun _ => ⟨?_, by rw [hmsToNat]; exact Nat.le_refl _, hlc, hlcapLe⟩⟩
        rw [BitVec.toInt_eq_toNat_cond, hmsToNat]
        simp only [show 2 * limbs.length < 2 ^ 32 by unfold lkMaxMpzLimbs at hlenLeMax; omega,
          ↓reduceIte]; rfl
      have haddrsLt : w.addrs.length + 1 < 2 ^ 64 := by
        have h0Not : 0 ∉ w.addrs.map BitVec.toNat := fun hmem => by
          obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmem; obtain ⟨oq, hHq⟩ := (w.domH q).mpr hq
          exact (w.objWf q oq (Or.inl hHq)).1 (BitVec.eq_of_toNat_eq heq)
        have h1Not : 1 ∉ w.addrs.map BitVec.toNat := fun hmem => by
          obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmem; obtain ⟨oq, hHq⟩ := (w.domH q).mpr hq
          have hsc := (w.objWf q oq (Or.inl hHq)).2.1
          rw [BitVec.eq_of_toNat_eq (show q.toNat = (1#64 : BitVec 64).toNat from heq)] at hsc
          exact absurd hsc (by decide)
        have hle2 := nodup_lt_len (2 ^ 64) (0 :: 1 :: w.addrs.map BitVec.toNat)
          (List.nodup_cons.mpr ⟨by simp [h0Not], List.nodup_cons.mpr ⟨h1Not,
            nodup_map_inj (fun _ _ h => BitVec.eq_of_toNat_eq h) w.nd⟩⟩) fun x hx => by
            simp only [List.mem_cons, List.mem_map] at hx
            rcases hx with rfl | rfl | ⟨q, _, rfl⟩ <;> first | decide | exact q.isLt
        simp at hle2; omega
      have hrmLive : (BitVec.ofNat 64 w.rm.liveObjs + 1#64).toNat =
          (p :: w.addrs).length + 0 + 0 := by
        have hlo := w.liveObjs; simp at hlo
        rw [hlo, BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; simp
      let H' := H.insert p eo
      have hcongr := lkHeapObjsMem_congr w.addrs fun q hq =>
        (lkHeapMap_insert_ne H (fun heq : q = p => hpNotAddrs (heq ▸ hq)) eo).symm
      let w' : LkZoneCoreData rt H' [] LkHeapMap.empty 0 AllocMap.empty 0 :=
        { w with
          regs := regs', live := live', rm := rm', addrs := p :: w.addrs,
          nd := List.nodup_cons.mpr ⟨hpNotAddrs, w.nd⟩, disjHQ := fun _ => Or.inr rfl,
          extra := fun _ _ h => by simp [AllocMap.empty] at h, liveObjs := hrmLive,
          domH := fun q => by
            by_cases hqp : q = p
            · subst hqp; simp [H', lkHeapMap_insert_self]
            · simp [H', lkHeapMap_insert_ne _ hqp, w.domH q, hqp],
          capPos := fun hpos => by
            obtain ⟨h1, h2, h3, h4, h5⟩ := w.capPos hpos
            have hneP : w.rm.delStack ≠ p := fun e => by rw [e, hpNone] at h2; nomatch h2
            have hneL : w.rm.delStack ≠ lp := fun e => by rw [e, hlpNone] at h2; nomatch h2
            exact ⟨h1, by dsimp only [live']; rw [AllocMap.insert_ne _ hneP,
              AllocMap.insert_ne _ hneL]; exact h2, h3, h4, h5⟩,
          objWf := fun q o hqo => by
            rcases hqo with h1 | h2
            · by_cases hqp : q = p
              · subst hqp; dsimp only [H'] at h1
                rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
                refine ⟨hpNe, hpSc, hpMod, by dsimp only [eo]; decide, AllocMap.insert_self _ _ _,
                  heoWf, fun d l hdl => ?_⟩
                simp only [eo, LkObjPayload.mpzBuf?, hlpNe, ↓reduceIte, Option.some.injEq,
                  Prod.mk.injEq] at hdl
                rcases hdl with ⟨rfl, rfl⟩
                exact ⟨hlpNe, hlpNeP, by dsimp only [live']; rw [AllocMap.insert_ne _ hlpNeP,
                  AllocMap.insert_self]⟩
              · dsimp only [H'] at h1; rw [lkHeapMap_insert_ne _ hqp] at h1
                have hw := w.objWf q o (Or.inl h1)
                have hqNeL : q ≠ lp := fun e => by
                  rw [e, hlpNone] at hw; exact absurd hw.2.2.2.2.1 (by simp)
                refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
                  by dsimp only [live']; rw [AllocMap.insert_ne _ hqp, AllocMap.insert_ne _ hqNeL]
                     exact hw.2.2.2.2.1, hw.2.2.2.2.2.1, fun d l hdl => ?_⟩
                have ⟨a1, a2, hl⟩ := hw.2.2.2.2.2.2 d l hdl
                exact ⟨a1, a2, by dsimp only [live']; rw [AllocMap.insert_ne _ (fun e => by
                  rw [e, hpNone] at hl; nomatch hl), AllocMap.insert_ne _ (fun e => by
                  rw [e, hlpNone] at hl; nomatch hl)]; exact hl⟩
            · simp [LkHeapMap.empty] at h2,
          liveDom := fun q => by
            dsimp only [live']; by_cases hqp : q = p
            · subst hqp; simp [AllocMap.insert_self]
            · by_cases hql : q = lp
              · subst hql; rw [AllocMap.insert_ne _ hlpNeP, AllocMap.insert_self]
                exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inr ⟨p, eo, lcap,
                  Or.inl (lkHeapMap_insert_self _ _ _),
                  by simp [eo, LkObjPayload.mpzBuf?, hlpNe]⟩))), fun _ => ⟨lcap, rfl⟩⟩
              · rw [AllocMap.insert_ne _ hqp, AllocMap.insert_ne _ hql, w.liveDom q]
                simp only [List.mem_cons, hqp, false_or, rm']
                have heqM : (∃ q0 o0 lc, (H q0 = some o0 ∨ LkHeapMap.empty q0 = some o0) ∧
                      o0.pay.mpzBuf? = some (q, lc)) ↔
                    (∃ q0 o0 lc, (H' q0 = some o0 ∨ LkHeapMap.empty q0 = some o0) ∧
                      o0.pay.mpzBuf? = some (q, lc)) := by
                  constructor <;> rintro ⟨q0, o0, lc, h1 | h2, hmb⟩
                  · refine ⟨q0, o0, lc, Or.inl ?_, hmb⟩
                    dsimp only [H']
                    rw [lkHeapMap_insert_ne _ (fun e => by subst e; rw [hpHnone] at h1; nomatch h1)]
                    exact h1
                  · exact ⟨q0, o0, lc, Or.inr h2, hmb⟩
                  · by_cases h0p : q0 = p
                    · subst h0p; dsimp only [H'] at h1
                      rw [lkHeapMap_insert_self, Option.some.injEq] at h1; subst h1
                      simp [eo, LkObjPayload.mpzBuf?, hlpNe] at hmb; exact absurd hmb.1.symm hql
                    · dsimp only [H'] at h1; rw [lkHeapMap_insert_ne _ h0p] at h1
                      exact ⟨q0, o0, lc, Or.inl h1, hmb⟩
                  · exact ⟨q0, o0, lc, Or.inr h2, hmb⟩
                simp only [heqM] }
      refine Or.inr ⟨some eo, hpNe, ?_, sep_pure_l.mpr ⟨fun q => ?_, ?_⟩⟩
      · unfold LkLocalOpt; simp only [hs, ↓reduceIte]
        exact ⟨eo, rfl, hpNe, hpSc, hpHnone, hpPnone, rfl, BitVec.ofNat 32 limbs.length,
          BitVec.ofNat 32 limbs.length, lp, limbs, lcap, rfl, hlpNe, hmsToNat, hpos, htop, hval⟩
      · by_cases hqp : q = p
        · subst hqp; exact Or.inr hpPnone
        · dsimp only [lkOptIns]; rw [lkHeapMap_insert_ne _ hqp]; exact hdisj q
      · refine sep_cast (lkCore_to_heapZoneInv (lkZoneCore_pack w'
          (F := LkPersistMem H_persist ⋆ F) ?_)) (by ac_rfl)
        dsimp only [LkZoneCoreData.mem, w', H', lkHeapObjsMem]
        rw [lkHeapMap_insert_self, ← hcongr, show lkDelStackMem rm' [] w.dsRest w.dsCapBytes =
          lkDelStackMem w.rm [] w.dsRest w.dsCapBytes from rfl]
        dsimp only [eo, rm', live', lkHeapObjsMem] at hm' ⊢; framecalc using hm'

private theorem lkDec_twoZone_local_wp {Γ : Env} (hDec : Γ.Has "lk_dec" lkDecSpec)
    {rt p : BitVec 64} {H0 H : LkHeapMap} {H_persist : LkPersistMap}
    {val : Nat} {o : Option LkHeapObj} {F : Mem 64 → Prop} {m : Mem 64}
    {rs : List Ty} {k : Tup Val [i32] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (hloc : LkLocalOpt H0 H_persist p val o) (hfresh : o.isSome → H p = none)
    (hm : (LkTwoZoneInv rt (lkOptIns H p o) H_persist ⋆ F) m)
    (hk : ∀ r m', (LkTwoZoneInv rt H H_persist ⋆ F) m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var p, ()) k) m := by
  refine wp_call_spec hDec ?_; dsimp only [vals, Arg.val, lkDecSpec]
  refine ⟨lkOptIns H p o, H_persist, F, hm, ?_⟩
  unfold LkLocalOpt at hloc; by_cases hs : val ≤ lkMaxSmallNat
  · simp only [hs, ↓reduceIte] at hloc; obtain ⟨rfl, rfl⟩ := hloc
    refine Or.inr (Or.inl ⟨Or.inr (Or.inl (isTaggedScalar_lkBox _)), fun m' _ hm' => ?_⟩)
    obtain ⟨_, _, w, _⟩ := lkTwoZone_unpack_core hm
    have hHnone : H (lkBox (BitVec.ofNat 64 val)) = none := by
      cases hHp : H (lkBox (BitVec.ofNat 64 val)) with
      | none => rfl
      | some eo =>
        have hsc := (w.objWf _ eo (Or.inl hHp)).2.1
        rw [isTaggedScalar_lkBox] at hsc; exact absurd hsc (by decide)
    dsimp only [lkOptIns, LkHeapMap.decSharedAt] at hm'; rw [hHnone] at hm'
    exact hk (0#32, ()) m' hm'
  · simp only [hs, ↓reduceIte] at hloc
    obtain ⟨eo, rfl, _, _, _, _, hhdr, ma, ms, md, ls, lc, hpay, _⟩ := hloc
    obtain ⟨_, hcap0, _, _⟩ := lkTwoZone_unpack_core hm
    have herase : (lkOptIns H p (some eo)).erase p = H := funext fun q => by
      by_cases hqp : q = p
      · subst hqp; simp [LkHeapMap.erase, hfresh rfl]
      · simp [lkOptIns, LkHeapMap.erase, LkHeapMap.insert, hqp]
    refine Or.inr (Or.inr ⟨eo, H, 0, lkHeapMap_insert_self _ _ _, by rw [hhdr]; decide,
      ⟨0, by rw [herase]; exact LkWorklistDropN.done (by rw [hpay]; rfl)⟩, hcap0,
      fun m' _ hm' => hk (1#32, ()) m' hm'⟩)

private theorem lkAllocMpzLimbs_twoZone_wp {Γ : Env}
    (hAlloc : Γ.Has "lk_alloc_mpz_limbs" lkAllocMpzLimbsSpec)
    {rt a : BitVec 64} {H : LkHeapMap} {H_persist : LkPersistMap} {aVal : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} {rs : List Ty}
    {k : Tup Val [i64] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (haGt : lkMaxSmallNat < aVal) (hden : LkNatDenotes H a aVal)
    (hm : (LkTwoZoneInv rt H H_persist ⋆ F) m)
    (hk : ∀ p m',
      ((p = 0#64 ∧ (LkTwoZoneInv rt H H_persist ⋆ F) m') ∨
       (∃ o : Option LkHeapObj, p ≠ 0#64 ∧ LkLocalOpt H H_persist p aVal o ∧
        (LkTwoZoneInv rt (lkOptIns H p o) H_persist ⋆ F) m')) → wp Γ Q X (k (p, ())) m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (Arg.var a, Arg.imm 16#64, ())) (fun p1 =>
      .load i64 (Arg.var p1.1) (fun d =>
        .let_ (Op.mk (.add i64) (Arg.var a, Arg.imm 12#64, ())) (fun p2 =>
          .load i32 (Arg.var p2.1) (fun sz =>
            .let_ (Op.mk (.zext 32 64) (Arg.var sz, ())) (fun sz64 =>
              .call (as := [i64, i64, i64]) (bs := [i64]) "lk_alloc_mpz_limbs"
                (Arg.var rt, Arg.var d, Arg.var sz64.1, ()) k)))))) m := by
  rcases hden with ⟨hle, _⟩ | ⟨_, e, ma, ms, md, ls, lc, hHa, _, hpay, hmd, hsz, hpos, htop, hval⟩
  · omega
  · obtain ⟨hdisj, _, w, hmW⟩ := lkTwoZone_unpack_core hm
    have hsplit := lkHeapObjsMem_split_mem H w.nd ((w.domH a).mp ⟨e, hHa⟩) hHa
    have hms64 := bv32_zext64_toNat hsz
    dsimp only [LkZoneCoreData.mem] at hmW; rw [hsplit] at hmW
    unfold LkHeapObj.atPtr at hmW; rw [hpay] at hmW
    unfold LkObjPayload.atPtr at hmW; simp only [hmd, ↓reduceIte] at hmW
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val, lkAllocMpzLimbsSpec]
      by_cases hgtMax : lkMaxMpzLimbs < (ms.setWidth 64).toNat
      · simp only [hgtMax, ↓reduceIte]; exact hk 0#64 m (Or.inl ⟨rfl, hm⟩)
      · simp only [hgtMax, ↓reduceIte]
        refine ⟨w.regs, w.live, w.rm, ls,
          LeanObjHdr.bytesRep.atPtr a e.hdr ⋆ cell (t := i32) (a + 8#64) ma ⋆
          cell (t := i32) (a + 12#64) ms ⋆ cell64 (a + 16#64) md ⋆
          region (a + 24#64) (e.cap - 24) ⋆
          region (md + BitVec.ofNat 64 (ls.length * 8)) (lc - ls.length * 8) ⋆
          lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H (w.addrs.erase a) ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F,
          by rw [hms64]; exact Nat.le_refl _, by framecalc using hmW, fun p m' hout => ?_⟩
        rw [hms64, List.take_length, hval] at hout
        have hll : limbLenNat aVal ≤ lkMaxMpzLimbs := by
          have h1 := limbLenNat_eq_of_nonzero_last hpos htop; rw [hval] at h1; omega
        exact hk p m' (lkNatOut_to_twoZone hdisj w (lkNatOut_mono (fun m0 h0 => by
          rw [hsplit]; unfold LkHeapObj.atPtr; rw [hpay]; unfold LkObjPayload.atPtr
          simp only [hmd, ↓reduceIte]; framecalc using h0) hout) (fun _ => hll))

private theorem lkNatMul_twoZone_wp {Γ : Env} (hMul : Γ.Has "lk_nat_mul" lkNatMulSpec)
    {rt pool x y : BitVec 64} {H : LkHeapMap} {H_persist : LkPersistMap} {xVal yVal : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} {rs : List Ty}
    {k : Tup Val [i64] → Expr Val Cont rs} {Q : Post rs} {X : XPost}
    (hx : LkNatDenotes H x xVal) (hy : LkNatDenotes H y yVal)
    (hm : (LkTwoZoneInv rt H H_persist ⋆ F) m)
    (hk : ∀ p m',
      ((p = 0#64 ∧ (LkTwoZoneInv rt H H_persist ⋆ F) m') ∨
       (∃ o : Option LkHeapObj, p ≠ 0#64 ∧ LkLocalOpt H H_persist p (xVal * yVal) o ∧
        (LkTwoZoneInv rt (lkOptIns H p o) H_persist ⋆ F) m')) → wp Γ Q X (k (p, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "lk_nat_mul"
      (Arg.var rt, Arg.var pool, Arg.var x, Arg.var y, ()) k) m := by
  obtain ⟨hdisj, _, w, hmW⟩ := lkTwoZone_unpack_core hm
  have hHeapSc : ∀ p e, H p = some e → isTaggedScalar p = false :=
    fun p e h => (w.objWf p e (Or.inl h)).2.1
  let Frame0 := lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem H_persist ⋆ F
  rcases sep_iff.mp (sep_cast hmW (by dsimp only [LkZoneCoreData.mem, Frame0]; ac_rfl) :
      ((MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm) ⋆
       (lkHeapObjsMem H w.addrs ⋆ Frame0)) m) with ⟨mA, mB, hmuAB, hdiAB, hmA, hmB⟩
  have hOne : ∀ (o : BitVec 64) (n : Nat) (ps : List (BitVec 64)) (G : Mem 64 → Prop) (m0 : Mem 64),
      ps.Nodup → (∀ e, H o = some e → o ∈ ps) → LkNatDenotes H o n → (lkHeapObjsMem H ps ⋆ G) m0 →
      ∃ (vo : Option (BitVec 32 × BitVec 64 × List (BitVec 64))) (ps' : List (BitVec 64))
        (R1 : Mem 64 → Prop),
        ps'.Nodup ∧ (∀ q, q ≠ o → q ∈ ps → q ∈ ps') ∧
        lkNatViewWf o n vo ∧ (lkNatViewMem o vo ⋆ lkHeapObjsMem H ps' ⋆ R1 ⋆ G) m0 ∧
        (∀ m1, (lkNatViewMem o vo ⋆ lkHeapObjsMem H ps' ⋆ R1 ⋆ G) m1 →
          (lkHeapObjsMem H ps ⋆ G) m1) := by
    intro o n ps G m0 hndP hdomP hden hm0
    rcases hden with ⟨hle, rfl⟩ | ⟨hgt, e, ma, ms, md, ls, lc, hHo, _, hpay, hmd, hsz, hpos, htop,
      hval⟩
    · exact ⟨none, ps, emp, hndP, fun _ _ h => h, ⟨hle, rfl⟩,
        by dsimp only [lkNatViewMem]; rw [emp_sep, sep_emp]; exact hm0,
        fun _ h => by dsimp only [lkNatViewMem] at h; rwa [emp_sep, sep_emp] at h⟩
    · have hsp := lkHeapObjsMem_split_mem H hndP (hdomP e hHo) hHo
      rw [hsp] at hm0; unfold LkHeapObj.atPtr at hm0; rw [hpay] at hm0
      unfold LkObjPayload.atPtr at hm0; simp only [hmd, ↓reduceIte] at hm0
      refine ⟨some (ms, md, ls), ps.erase o, LeanObjHdr.bytesRep.atPtr o e.hdr ⋆
        cell (t := i32) (o + 8#64) ma ⋆ region (o + 24#64) (e.cap - 24) ⋆
        region (md + BitVec.ofNat 64 (ls.length * 8)) (lc - ls.length * 8),
        List.Nodup.erase o hndP, fun q hne h => (List.mem_erase_of_ne hne).mpr h,
        ⟨hgt, hHeapSc o e hHo, hmd, hsz, hpos, htop, hval⟩,
        by dsimp only [lkNatViewMem]; framecalc using hm0, fun m1 hm1 => ?_⟩
      rw [hsp]; unfold LkHeapObj.atPtr; rw [hpay]; unfold LkObjPayload.atPtr
      simp only [hmd, ↓reduceIte]; dsimp only [lkNatViewMem] at hm1; framecalc using hm1
  have hExtract : ∃ (vx vy : Option (BitVec 32 × BitVec 64 × List (BitVec 64)))
      (Rrest : Mem 64 → Prop),
      lkNatViewWf x xVal vx ∧ lkNatViewWf y yVal vy ∧ (lkNatPairViewMem x y vx vy ⋆ Rrest) mB ∧
      (∀ m0, (lkNatPairViewMem x y vx vy ⋆ Rrest) m0 →
        (lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem H w.addrs ⋆
         lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem H_persist ⋆ F) m0) := by
    obtain ⟨vx, ps1, R1, hnd1, hdom1, hwfX, hm1, hback1⟩ :=
      hOne x xVal w.addrs Frame0 mB w.nd (fun e h => (w.domH x).mp ⟨e, h⟩) hx hmB
    by_cases hxy : x = y
    · subst hxy
      have hveq := lkNatDenotes_functional hHeapSc hx hy; subst hveq
      refine ⟨vx, vx, lkHeapObjsMem H ps1 ⋆ R1 ⋆ Frame0, hwfX, hwfX,
        sep_mono (P := lkNatViewMem x vx) (P' := lkNatPairViewMem x x vx vx)
          (fun _ h => Or.inl ⟨rfl, rfl, h⟩) (sep_cast hm1 (by ac_rfl)), fun m0 hm0 => ?_⟩
      rcases sep_or_l.mp hm0 with hAl | hDj
      · rw [sep_pure_l, sep_pure_l] at hAl
        have h2 := hback1 m0 (sep_cast hAl.2.2 (by ac_rfl))
        dsimp only [Frame0] at h2; framecalc using h2
      · cases vx with
        | none =>
          dsimp only [lkNatViewMem] at hDj; rw [emp_sep, emp_sep] at hDj
          have h2 := hback1 m0 (by
            dsimp only [lkNatViewMem]; rw [emp_sep]; exact sep_cast hDj (by ac_rfl))
          dsimp only [Frame0] at h2; framecalc using h2
        | some t =>
          exfalso; dsimp only [lkNatViewMem] at hDj
          exact sep_disjoint_mem_ne (sep_cast hDj (by ac_rfl) :
            (cell64 (x + 16#64) t.2.1 ⋆ (cell64 (x + 16#64) t.2.1 ⋆
              (cell (t := i32) (x + 12#64) t.1 ⋆ cell (t := i32) (x + 12#64) t.1 ⋆
               array64 t.2.1 t.2.2 ⋆ array64 t.2.1 t.2.2 ⋆
               lkHeapObjsMem H ps1 ⋆ R1 ⋆ Frame0))) m0)
            (fun _ => cell64_mem_base)
            (fun _ h => sep_mem_of_left h (fun _ => cell64_mem_base)) rfl
    · obtain ⟨vy, ps2, R2, _, _, hwfY, hm2, hback2⟩ := hOne y yVal ps1
        (lkNatViewMem x vx ⋆ R1 ⋆ Frame0) mB hnd1
        (fun e h => hdom1 y (Ne.symm hxy) ((w.domH y).mp ⟨e, h⟩)) hy (sep_cast hm1 (by ac_rfl))
      refine ⟨vx, vy, lkHeapObjsMem H ps2 ⋆ R2 ⋆ R1 ⋆ Frame0, hwfX, hwfY,
        sep_mono (P := lkNatViewMem x vx ⋆ lkNatViewMem y vy) (P' := lkNatPairViewMem x y vx vy)
          (fun _ h => Or.inr h) (sep_cast hm2 (by ac_rfl)), fun m0 hm0 => ?_⟩
      rcases sep_or_l.mp hm0 with hAl | hDj
      · rw [sep_pure_l] at hAl; exact absurd hAl.1 hxy
      · have h2 := hback1 m0 (sep_cast (hback2 m0 (sep_cast hDj (by ac_rfl))) (by ac_rfl))
        dsimp only [Frame0] at h2; framecalc using h2
  obtain ⟨vx, vy, Rrest, hwfX, hwfY, hmPair, hBack⟩ := hExtract
  have hmCall : (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
      lkNatPairViewMem x y vx vy ⋆ Rrest) m :=
    sep_cast (sep_iff.mpr ⟨mA, mB, hmuAB, hdiAB, hmA, hmPair⟩) (by ac_rfl)
  refine wp_call_spec hMul ?_
  dsimp only [vals, Arg.val, lkNatMulSpec]
  refine ⟨w.regs, w.live, w.rm, xVal, yVal, vx, vy, Rrest, hwfX, hwfY, hmCall,
    fun p m' hout hlenMax =>
      hk p m' (lkNatOut_to_twoZone hdisj w (lkNatOut_mono hBack hout) hlenMax)⟩

public section

theorem lk_nat_pow_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_mpz_limbs" lkAllocMpzLimbsSpec)
    (hMul : Γ.Has "lk_nat_mul" lkNatMulSpec)
    (hDec : Γ.Has "lk_dec" lkDecSpec) :
    ∀ xs m Q X, lkNatPowSpec xs m Q X → Func.wp Γ lk_nat_pow.body xs m Q X := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q X ⟨H0, H_persist, aVal, bVal, F, haDen, hbDen, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_pow, lk_nat_pow_body]
  obtain ⟨_, _, w0, _⟩ := lkTwoZone_unpack_core hm
  have hSc0 : ∀ p e, H0 p = some e → isTaggedScalar p = false :=
    fun p e h => (w0.objWf p e (Or.inl h)).2.1
  have hDen1 : ∀ o n, LkNatDenotes H0 o n → (o = 1#64 ↔ n = 0) := fun o n hd => by
    rw [show (1#64 : BitVec 64) = lkBox (BitVec.ofNat 64 0) by decide]
    exact lkDen_box_iff hSc0 (k := 0) (by unfold lkMaxSmallNat; omega) hd
  have hDen3 : a = 3#64 ↔ aVal = 1 := by
    rw [show (3#64 : BitVec 64) = lkBox (BitVec.ofNat 64 1) by decide]
    exact lkDen_box_iff hSc0 (k := 1) (by unfold lkMaxSmallNat; omega) haDen
  by_cases hb0 : bVal = 0
  · have hbEq1 : b = 1#64 := (hDen1 b bVal hbDen).mpr hb0
    sym => fsteps; ftactic => exact Or.inr (by
      simp [hb0, show 1 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; omega]; exact ⟨by decide, hm⟩)
  · have hbNe1 : b ≠ 1#64 := fun h => hb0 ((hDen1 b bVal hbDen).mp h)
    by_cases ha0 : aVal = 0
    · have haEq1 : a = 1#64 := (hDen1 a aVal haDen).mpr ha0
      sym => fsteps; ftactic => exact Or.inr (by
        simp [ha0, Nat.zero_pow (Nat.pos_of_ne_zero hb0),
          show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; omega]; exact ⟨by decide, hm⟩)
    · have haNe1 : a ≠ 1#64 := fun h => ha0 ((hDen1 a aVal haDen).mp h)
      by_cases ha1 : aVal = 1
      · have haEq3 : a = 3#64 := hDen3.mpr ha1
        sym => fsteps; ftactic => exact Or.inr (by
          simp [ha1, show 1 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; omega]; exact ⟨by decide, hm⟩)
      · have haNe3 : a ≠ 3#64 := fun h => ha1 (hDen3.mp h)
        rcases hbDen with ⟨hbLe, rfl⟩ | ⟨hbGt, eB, _, _, _, _, _, hHb, _⟩
        · have hbSc := isTaggedScalar_lkBox (BitVec.ofNat 64 bVal)
          have hbOdd : (lkBox (BitVec.ofNat 64 bVal) &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hbSc
          have hbBv : (BitVec.ofNat 64 bVal).toNat = bVal := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hbLe; omega)]
          have heToNat : (lkBox (BitVec.ofNat 64 bVal) >>> (1 : BitVec 64)).toNat = bVal :=
            bv64_shr1_toNat (by rw [lkBox_unbox_small _ (by rw [hbBv]; exact hbLe), hbBv])
          by_cases heBig : 0xFFFFFFFF < bVal
          · have hgtBv : (0xFFFFFFFF#64 : BitVec 64).ult
                (lkBox (BitVec.ofNat 64 bVal) >>> (1 : BitVec 64)) = true := by
              unfold BitVec.ult; rw [heToNat]; simp [heBig]
            sym => fsteps; ftactic => exact Or.inl ⟨rfl, hm⟩
          · have hleBv : (0xFFFFFFFF#64 : BitVec 64).ult
                (lkBox (BitVec.ofNat 64 bVal) >>> (1 : BitVec 64)) = false := by
              unfold BitVec.ult; rw [heToNat]; simp [heBig]
            have hPostAcc : ∀ (acc : BitVec 64) (oAcc : Option LkHeapObj) (m' : Mem 64),
                LkLocalOpt H0 H_persist acc (aVal ^ bVal) oAcc →
                (LkTwoZoneInv rt (lkOptIns H0 acc oAcc) H_persist ⋆ F) m' →
                Q (acc, ()) m' := fun acc oAcc m' hloc hm' => by
              refine hQ acc m' (Or.inr ?_); unfold LkLocalOpt at hloc
              by_cases hs : aVal ^ bVal ≤ lkMaxSmallNat
              · simp only [hs, ↓reduceIte] at hloc ⊢; obtain ⟨rfl, rfl⟩ := hloc; exact ⟨rfl, hm'⟩
              · simp only [hs, ↓reduceIte] at hloc ⊢
                obtain ⟨eo, rfl, hp1, hp2, hp3, hp4, hhdr, ma, ms, md, ls, lc, hpay, hmd, hsz,
                  hpos, htop, hval⟩ := hloc
                exact ⟨eo, hp1, hp2, hp3, hp4, hhdr,
                  Or.inr ⟨by omega, eo, ma, ms, md, ls, lc, lkHeapMap_insert_self _ _ _,
                    by rw [hhdr]; rfl, hpay, hmd, hsz, hpos, htop, hval⟩, hm'⟩
            sym => fsteps_nogrp; ftactic =>
                refine wp_join_group
                  (fun p m1 => ∃ oBase : Option LkHeapObj, LkLocalOpt H0 H_persist p.1 aVal oBase ∧
                    (LkTwoZoneInv rt (lkOptIns H0 p.1 oBase) H_persist ⋆ F) m1)
                  (fun _ ⟨base0, ⟨⟩⟩ m1 ⟨oBase0, hlocB0, hm1⟩ => ?_) (fun Jb hJb => ?_)
                · dsimp only at hlocB0 hm1
                  sym => fsteps_nogrp; ftactic =>
                      refine wp_while_record (ts := [i64, i64, i64])
                        (α := BitVec 64 × BitVec 64 × BitVec 64 × Nat × Nat ×
                          Option LkHeapObj × Option LkHeapObj)
                        (fun st => (st.1, st.2.1, st.2.2.1, ())) (fun st => st.1.toNat)
                        (fun st =>
                          st.2.2.2.1 * st.2.2.2.2.1 ^ st.1.toNat = aVal ^ bVal ∧
                          LkLocalOpt H0 H_persist st.2.1 st.2.2.2.1 st.2.2.2.2.2.1 ∧
                          LkLocalOpt (lkOptIns H0 st.2.1 st.2.2.2.2.2.1) H_persist
                            st.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.2)
                        (fun st => LkTwoZoneInv rt
                          (lkOptIns (lkOptIns H0 st.2.1 st.2.2.2.2.2.1) st.2.2.1 st.2.2.2.2.2.2)
                          H_persist) F
                        (fun _L hL => by
                          dsimp only [wp, vals, Arg.val]
                          exact hL (lkBox (BitVec.ofNat 64 bVal) >>> 1, 3#64, base0, 1, aVal,
                              none, oBase0) m1
                            ⟨by rw [show (lkBox (BitVec.ofNat 64 bVal) >>> 1).toNat = bVal from
                                  heToNat, Nat.one_mul],
                             by unfold LkLocalOpt; simp [show 1 ≤ lkMaxSmallNat by
                                  unfold lkMaxSmallNat; omega]; decide, hlocB0⟩ hm1)
                        fun _L ⟨eL, accL, baseL, accV, baseV, oAcc, oBase⟩ mL hInv hmL ih => ?_
                      obtain ⟨hpowEq, hlocA, hlocB⟩ := hInv
                      dsimp only at hpowEq hlocA hlocB hmL; dsimp only [Blocks.get]
                      have hfreshB := lkLocalOpt_fresh hlocB; have hfreshA := lkLocalOpt_fresh hlocA
                      have hABne := lkOptIns_ne_of_fresh hfreshB
                      have hfreshA_B : oAcc.isSome → (lkOptIns H0 baseL oBase) accL = none :=
                        fun h1 => (lkOptIns_ne_none (hABne h1)).mpr (hfreshA h1)
                      by_cases hePos : 0 < eL.toNat
                      · have hugt : (0#64 : BitVec 64).ult eL = true := by
                          unfold BitVec.ult; simp [hePos]
                        sym => fsteps_nogrp; ftactic =>
                            refine wp_join_group
                              (fun p m2 => ∃ (accV1 : Nat) (oAcc1 : Option LkHeapObj),
                                accV1 * baseV ^ (2 * (eL.toNat / 2)) = aVal ^ bVal ∧
                                LkLocalOpt H0 H_persist p.1 accV1 oAcc1 ∧
                                LkLocalOpt (lkOptIns H0 p.1 oAcc1) H_persist baseL baseV oBase ∧
                                (LkTwoZoneInv rt (lkOptIns (lkOptIns H0 p.1 oAcc1) baseL oBase)
                                  H_persist ⋆ F) m2)
                              (fun _ ⟨acc1, ⟨⟩⟩ m2 ⟨accV1, oAcc1, hpow1, hlocA1, hlocB1, hm2⟩ => ?_)
                              (fun Jm hJm => ?_)
                            · dsimp only at hlocA1 hlocB1 hm2
                              have hfreshB1 := lkLocalOpt_fresh hlocB1
                              have hfreshA1 := lkLocalOpt_fresh hlocA1
                              have he1ToNat : (eL >>> (1 : BitVec 64)).toNat = eL.toNat / 2 := by
                                rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
                                  show (1 : BitVec 64).toNat = 1 from rfl,
                                  Nat.shiftRight_eq_div_pow, Nat.pow_one]
                              by_cases he1Zero : eL.toNat / 2 = 0
                              · have he1Eq0 : (eL >>> (1 : BitVec 64)) = 0#64 :=
                                  BitVec.eq_of_toNat_eq (by rw [he1ToNat, he1Zero]; rfl)
                                have hpowEnd : accV1 = aVal ^ bVal := by simpa [he1Zero] using hpow1
                                sym => fsteps_nogrp; ftactic =>
                                    refine lkDec_twoZone_local_wp hDec hlocB1 hfreshB1 hm2
                                      fun _ m3 hm3 => by
                                        dsimp only [wp]
                                        exact hPostAcc acc1 oAcc1 m3 (hpowEnd ▸ hlocA1) hm3
                              · have he1Ne0 : (eL >>> (1 : BitVec 64)) ≠ 0#64 := fun hz =>
                                  he1Zero (by rw [← he1ToNat, hz]; rfl)
                                have hdenB1 : LkNatDenotes
                                    (lkOptIns (lkOptIns H0 acc1 oAcc1) baseL oBase) baseL baseV :=
                                  lkLocalOpt_denotes hlocB1 fun eo heq => by
                                    rw [heq]; exact lkHeapMap_insert_self _ _ _
                                sym => fsteps_nogrp; ftactic =>
                                    refine lkNatMul_twoZone_wp hMul hdenB1 hdenB1 hm2
                                      fun nextB m3 hresB => ?_
                                    rcases hresB with ⟨rfl, hm3⟩ | ⟨oNextB, hnbNe0, hlocNB, hm3⟩
                                    · refine lkDec_twoZone_local_wp hDec hlocB1 hfreshB1 hm3
                                        fun _ m4 hm4 => ?_
                                      sym => fsteps_nogrp; ftactic =>
                                          refine lkDec_twoZone_local_wp hDec hlocA1 hfreshA1 hm4
                                            fun _ m5 hm5 => by
                                              dsimp only [wp]; exact hQ 0#64 m5 (Or.inl ⟨rfl, hm5⟩)
                                    · have hBneNB := lkOptIns_ne_of_fresh (lkLocalOpt_fresh hlocNB)
                                      have hm3c : (LkTwoZoneInv rt
                                          (lkOptIns (lkOptIns (lkOptIns H0 acc1 oAcc1) nextB oNextB)
                                            baseL oBase) H_persist ⋆ F) m3 := by
                                        rwa [lkOptIns_comm (fun h1 h2 => Ne.symm (hBneNB h2 h1))]
                                      refine lkDec_twoZone_local_wp hDec hlocB1
                                        (fun h1 => (lkOptIns_ne_none (hBneNB h1)).mpr (hfreshB1 h1))
                                        hm3c fun _ m4 hm4 => ?_
                                      sym => fsteps_nogrp; ftactic =>
                                          exact ih (eL >>> 1, acc1, nextB, accV1, baseV * baseV,
                                              oAcc1, oNextB) m4
                                            (by show (eL >>> 1).toNat < eL.toNat
                                                rw [show (eL >>> 1).toNat = eL.toNat / 2 from
                                                  he1ToNat]; omega)
                                            ⟨by show accV1 * (baseV * baseV) ^ (eL >>> 1).toNat =
                                                  aVal ^ bVal
                                                rw [show (eL >>> 1).toNat = eL.toNat / 2 from
                                                  he1ToNat, ← Nat.pow_two, ← Nat.pow_mul]
                                                exact hpow1, hlocA1,
                                             lkLocalOpt_mono hlocNB fun h1 h4 =>
                                               (lkOptIns_ne_none fun h2 =>
                                                 Ne.symm (hBneNB h2 h1)).mp h4⟩ hm4
                            · by_cases hodd : (eL &&& 1#64) = 0#64
                              · have hev : eL.toNat % 2 = 0 := by
                                  have h1 := congrArg BitVec.toNat hodd
                                  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                    Nat.and_one_is_mod] at h1; exact h1
                                sym => fsteps; ftactic => exact ⟨accV, oAcc,
                                  by rw [show 2 * (eL.toNat / 2) = eL.toNat by omega]; exact hpowEq,
                                  hlocA, hlocB, hmL⟩
                              · have hoddNat : eL.toNat % 2 = 1 := by
                                  have hne : (eL &&& 1#64).toNat ≠ 0 :=
                                    fun h => hodd (BitVec.eq_of_toNat_eq h)
                                  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
                                    Nat.and_one_is_mod] at hne; omega
                                have hpowMul : (accV * baseV) * baseV ^ (2 * (eL.toNat / 2)) =
                                    aVal ^ bVal := by
                                  rw [show eL.toNat = 2 * (eL.toNat / 2) + 1 by omega,
                                    Nat.pow_succ] at hpowEq; rw [← hpowEq]; ac_rfl
                                have hdenA : LkNatDenotes
                                    (lkOptIns (lkOptIns H0 accL oAcc) baseL oBase) accL accV :=
                                  lkLocalOpt_denotes hlocA fun eo heq => by
                                    rw [lkOptIns_comm hABne, heq]; exact lkHeapMap_insert_self _ _ _
                                have hdenB : LkNatDenotes
                                    (lkOptIns (lkOptIns H0 accL oAcc) baseL oBase) baseL baseV :=
                                  lkLocalOpt_denotes hlocB fun eo heq => by
                                    rw [heq]; exact lkHeapMap_insert_self _ _ _
                                sym => fsteps_nogrp; ftactic =>
                                    refine lkNatMul_twoZone_wp hMul hdenA hdenB hmL
                                      fun nextA m2 hresA => ?_
                                    rcases hresA with ⟨rfl, hm2⟩ | ⟨oNextA, hnaNe0, hlocNA, hm2⟩
                                    · have hm2c : (LkTwoZoneInv rt
                                          (lkOptIns (lkOptIns H0 baseL oBase) accL oAcc)
                                          H_persist ⋆ F) m2 := by
                                        rwa [lkOptIns_comm (fun h1 h2 => Ne.symm (hABne h2 h1))]
                                      refine lkDec_twoZone_local_wp hDec hlocA hfreshA_B hm2c
                                        fun _ m3 hm3 => ?_
                                      sym => fsteps_nogrp; ftactic =>
                                          refine lkDec_twoZone_local_wp hDec hlocB
                                            (fun hs => (lkOptIns_ne_none fun h1 =>
                                              Ne.symm (hABne h1 hs)).mp (hfreshB hs)) hm3
                                            fun _ m4 hm4 => by
                                              dsimp only [wp]; exact hQ 0#64 m4 (Or.inl ⟨rfl, hm4⟩)
                                    · have hfreshNA := lkLocalOpt_fresh hlocNA
                                      have hBneNA := lkOptIns_ne_of_fresh hfreshNA
                                      have hAneNA := lkOptIns_ne_of_fresh (fun h2 => by
                                        have h := hfreshNA h2; rwa [lkOptIns_comm hABne] at h)
                                      have hm2c : (LkTwoZoneInv rt
                                          (lkOptIns (lkOptIns (lkOptIns H0 nextA oNextA)
                                            baseL oBase) accL oAcc) H_persist ⋆ F) m2 := by
                                        rwa [← lkOptIns_rot3 hABne hAneNA hBneNA]
                                      refine lkDec_twoZone_local_wp hDec hlocA (fun h1 =>
                                          (lkOptIns_ne_none (hABne h1)).mpr
                                            ((lkOptIns_ne_none (hAneNA h1)).mpr (hfreshA h1)))
                                        hm2c fun _ m3 hm3 => ?_
                                      sym => fsteps; ftactic =>
                                          exact ⟨accV * baseV, oNextA, hpowMul,
                                            lkLocalOpt_mono hlocNA (fun h1 h4 =>
                                              (lkOptIns_ne_none fun h2 => Ne.symm (hAneNA h2 h1)).mp
                                                ((lkOptIns_ne_none fun h2 =>
                                                  Ne.symm (hBneNA h2 h1)).mp h4)),
                                            lkLocalOpt_mono hlocB (fun h1 h4 =>
                                              (lkOptIns_ne_none (hBneNA h1)).mpr
                                                ((lkOptIns_ne_none fun h2 =>
                                                  Ne.symm (hABne h2 h1)).mp h4)), hm3⟩
                      · have hugt : (0#64 : BitVec 64).ult eL = false := by
                          unfold BitVec.ult; simp [hePos]
                        have hpowEnd : accV = aVal ^ bVal := by
                          simpa [show eL.toNat = 0 by omega] using hpowEq
                        sym => fsteps_nogrp; ftactic =>
                            refine lkDec_twoZone_local_wp hDec hlocB hfreshB hmL fun _ m2 hm2 => by
                              dsimp only [wp]; exact hPostAcc accL oAcc m2 (hpowEnd ▸ hlocA) hm2
                · have haDen0 := haDen
                  rcases haDen with ⟨haLe, rfl⟩ | ⟨haGt, eA, _, _, _, _, _, hHa, _⟩
                  · have haOdd : (lkBox (BitVec.ofNat 64 aVal) &&& 1#64) ≠ 0#64 :=
                      bne_iff_ne.mp (isTaggedScalar_lkBox _)
                    sym => fsteps; ftactic => exact ⟨none, by unfold LkLocalOpt; simp [haLe], hm⟩
                  · have haEv := and_one_eq_zero_of_not_scalar (hSc0 a eA hHa)
                    sym => fsteps_nogrp; ftactic =>
                        refine lkAllocMpzLimbs_twoZone_wp hAlloc haGt haDen0 hm
                          fun base0 m1 hres => ?_
                        rcases hres with ⟨rfl, hm1⟩ | ⟨oBase0, hbNe, hlocB, hm1⟩
                        · sym => fsteps_nogrp; ftactic => exact hQ 0#64 m1 (Or.inl ⟨rfl, hm1⟩)
                        · sym => fsteps; ftactic => exact ⟨oBase0, hlocB, hm1⟩
        · have hbEv := and_one_eq_zero_of_not_scalar (hSc0 b eB hHb)
          sym => fsteps; ftactic => exact Or.inl ⟨rfl, hm⟩

end

end LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
