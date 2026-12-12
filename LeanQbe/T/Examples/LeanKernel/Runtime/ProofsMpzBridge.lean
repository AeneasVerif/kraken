/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Std.BigNum.LeanNat.Spec
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Std.BigNum.LeanNat.Proofs.ArithProofs
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.BigNumMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# FrameCalc WP Soundness Proofs for `LkMpz` <-> `LeanNat` Bridge (`ProofsMpzBridge.lean`)

`Γ`-parametric FrameCalc WP soundness proofs (`framecalc.check true`, `<= std3`, `0` `sorry`) for
the `LkMpz` <-> `LeanNat` arbitrary-precision `Nat` bridge (`LK_MAX_SMALL_NAT = 2^63 - 1`):
1. Pure inline-scalar boundary & canonicality theorems (`lkBox_unbox_small`,
   `isTaggedScalar_lkBox`, `lkNatDenotes_scalar_iff`, `lkNatDenotes_scalar_lt_mpz`).
2. Core bridge WP proofs: `lk_alloc_mpz_u64_wp`, `lk_nat_from_u64_wp`, `lk_nat_to_u64_sat_wp`,
   `lk_nat_to_ln_wp`, `lk_ln_to_nat_wp`.
3. Arithmetic & comparison WP proofs across all scalar/mpz combinations (including the
   `(2^63 - 1) + 1 -> 2^63` promotion boundary): `lk_nat_beq_wp`, `lk_nat_ble_wp`,
   `lk_nat_succ_wp`, `lk_nat_add_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Index64
open LeanQbe.T.C0Grind
open LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.LeanNat
open LeanQbe.T.Std.BigNum.LeanNat.Proofs
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Arithmetic, Region & Allocation Helpers -/

private theorem nat_two_mul_or_one (k : Nat) : (2 * k ||| 1) = 2 * k + 1 := by
  rw [show 2 * k = k <<< 1 by rw [Nat.shiftLeft_eq]; omega,
    ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2 ^ 1), Nat.shiftLeft_eq]

private theorem wp_call_spec {Γ : Env} {fn : String} {as bs rs : List Ty}
    {S : Spec as bs} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hHas : Γ.Has fn S)
    (hPre : S (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call fn args k) m :=
  wp_call_of_spec args k (hHas _ m _ X hPre)

private theorem and_one_eq_zero_of_not_scalar {o : BitVec 64}
    (h : isTaggedScalar o = false) : (o &&& 1#64) = 0#64 := by
  unfold isTaggedScalar at h
  simpa [bne] using h

private theorem bv64_shl1_or1_eq_lkBox (n : BitVec 64) :
    (n <<< (1 : BitVec 64)) ||| (1 : BitVec 64) = lkBox n := by
  unfold lkBox; rw [BitVec.shiftLeft_eq']; rfl

private theorem bv64_ushr1_eq_lkUnbox (o : BitVec 64) :
    o >>> (1 : BitVec 64) = lkUnbox o := by
  unfold lkUnbox; rw [BitVec.ushiftRight_eq']; rfl

private theorem lkBox_toNat (n : BitVec 64) (hle : n.toNat ≤ lkMaxSmallNat) :
    (lkBox n).toNat = 2 * n.toNat + 1 := by
  unfold lkMaxSmallNat at hle
  unfold lkBox
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, show (1#64 : BitVec 64).toNat = 1 from rfl,
    Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm n.toNat 2,
    Nat.mod_eq_of_lt (by omega : 2 * n.toNat < 2 ^ 64), nat_two_mul_or_one]

private theorem lkUnbox_toNat (o : BitVec 64) : (lkUnbox o).toNat = o.toNat / 2 := by
  unfold lkUnbox
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

private theorem isTaggedScalar_of_mod16 {p : BitVec 64} (h : p.toNat % 16 = 0) :
    isTaggedScalar p = false := by
  have hand : p &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
    change p.toNat % 2 = 0
    omega
  simp [isTaggedScalar, hand]

private theorem sameRegionsGeom_refl (regs : List RegionEntry) : SameRegionsGeom regs regs :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

private theorem sameRegionsGeom_trans {r1 r2 r3 : List RegionEntry}
    (h12 : SameRegionsGeom r1 r2) (h23 : SameRegionsGeom r2 r3) : SameRegionsGeom r1 r3 := by
  refine ⟨h23.1.trans h12.1, fun i hi1 hi3 => ?_⟩
  have hi2 : i < r2.length := h12.1.symm ▸ hi1
  have a := h12.2 i hi1 hi2
  have b := h23.2 i hi2 hi3
  exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩

private theorem lkMkMpzHdr_toWord :
    lkMkMpzHdr.toWord = (1#64 ||| (24#64 <<< 32#64) ||| (250#64 <<< 56#64)) := by
  decide

private theorem setWidth32_ofNat64 (n : Nat) (hlt : n < 2 ^ 32) :
    (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt hlt]

private theorem region_split_u64 {p : BitVec 64} {cap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hge : 8 ≤ cap) (hfit : cap ≤ 2 ^ 64) (hm : (region p cap ⋆ R) m) :
    ∃ v0 : BitVec 64, (cell64 p v0 ⋆ region (p + 8#64) (cap - 8) ⋆ R) m := by
  have hsplit : region p cap = (region p 8 ⋆ region (p + 8#64) (cap - 8)) := by
    have h := region_split (a := p) (n1 := 8) (n2 := cap - 8) (by omega)
    rwa [Nat.add_sub_of_le hge] at h
  rw [hsplit] at hm
  have hm0 : (region p 8 ⋆ (region (p + 8#64) (cap - 8) ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hm1 : ((fun f => ∃ v0 : BitVec 64, cell64 p v0 f) ⋆
      (region (p + 8#64) (cap - 8) ⋆ R)) m :=
    sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf) hm0
  rw [sep_ex_l] at hm1
  obtain ⟨v0, hv0⟩ := hm1
  exact ⟨v0, sep_cast hv0 (by ac_rfl)⟩

private theorem region_split_mpz_hdr {p : BitVec 64} {cap : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} (hge : 24 ≤ cap) (hfit : cap ≤ 2 ^ 64) (hm : (region p cap ⋆ R) m) :
    ∃ (w0 : BitVec 64) (w1 w2 : BitVec 32) (w3 : BitVec 64),
      (cell64 p w0 ⋆ cell (t := i32) (p + 8#64) w1 ⋆ cell (t := i32) (p + 12#64) w2 ⋆
       cell64 (p + 16#64) w3 ⋆ region (p + 24#64) (cap - 24) ⋆ R) m := by
  have ha12 : p + 8#64 + 4#64 = p + 12#64 := by bv_omega
  have ha16 : p + 12#64 + 4#64 = p + 16#64 := by bv_omega
  have ha24 : p + 16#64 + 8#64 = p + 24#64 := by bv_omega
  have hsp : region p cap = (region p 8 ⋆ region (p + 8#64) 4 ⋆ region (p + 12#64) 4 ⋆
      region (p + 16#64) 8 ⋆ region (p + 24#64) (cap - 24)) := by
    have h1 := region_split (a := p) (n1 := 8) (n2 := cap - 8) (by omega)
    rw [Nat.add_sub_of_le (by omega : 8 ≤ cap)] at h1
    have h2 := region_split (a := p + 8#64) (n1 := 4) (n2 := cap - 12) (by omega)
    rw [show 4 + (cap - 12) = cap - 8 by omega, ha12] at h2
    have h3 := region_split (a := p + 12#64) (n1 := 4) (n2 := cap - 16) (by omega)
    rw [show 4 + (cap - 16) = cap - 12 by omega, ha16] at h3
    have h4 := region_split (a := p + 16#64) (n1 := 8) (n2 := cap - 24) (by omega)
    rw [show 8 + (cap - 24) = cap - 16 by omega, ha24] at h4
    rw [h1, h2, h3, h4]
    ac_rfl
  rw [hsp] at hm
  have hm0' : (region p 8 ⋆ (region (p + 8#64) 4 ⋆ region (p + 12#64) 4 ⋆
      region (p + 16#64) 8 ⋆ region (p + 24#64) (cap - 24) ⋆ R)) m := sep_cast hm (by ac_rfl)
  have hm0 : ((fun f => ∃ w0 : BitVec 64, cell64 p w0 f) ⋆
      (region (p + 8#64) 4 ⋆ region (p + 12#64) 4 ⋆ region (p + 16#64) 8 ⋆
       region (p + 24#64) (cap - 24) ⋆ R)) m :=
    sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf) hm0'
  rw [sep_ex_l] at hm0; obtain ⟨w0, hm0⟩ := hm0
  have hm1' : (region (p + 8#64) 4 ⋆ (cell64 p w0 ⋆ region (p + 12#64) 4 ⋆
      region (p + 16#64) 8 ⋆ region (p + 24#64) (cap - 24) ⋆ R)) m := sep_cast hm0 (by ac_rfl)
  have hm1 : ((fun f => ∃ w1 : BitVec 32, cell (t := i32) (p + 8#64) w1 f) ⋆
      (cell64 p w0 ⋆ region (p + 12#64) 4 ⋆ region (p + 16#64) 8 ⋆
       region (p + 24#64) (cap - 24) ⋆ R)) m :=
    sep_mono (fun _ hf => region_to_cell_bits (b := 4) hf) hm1'
  rw [sep_ex_l] at hm1; obtain ⟨w1, hm1⟩ := hm1
  have hm2' : (region (p + 12#64) 4 ⋆ (cell64 p w0 ⋆ cell (t := i32) (p + 8#64) w1 ⋆
      region (p + 16#64) 8 ⋆ region (p + 24#64) (cap - 24) ⋆ R)) m := sep_cast hm1 (by ac_rfl)
  have hm2 : ((fun f => ∃ w2 : BitVec 32, cell (t := i32) (p + 12#64) w2 f) ⋆
      (cell64 p w0 ⋆ cell (t := i32) (p + 8#64) w1 ⋆ region (p + 16#64) 8 ⋆
       region (p + 24#64) (cap - 24) ⋆ R)) m :=
    sep_mono (fun _ hf => region_to_cell_bits (b := 4) hf) hm2'
  rw [sep_ex_l] at hm2; obtain ⟨w2, hm2⟩ := hm2
  have hm3' : (region (p + 16#64) 8 ⋆ (cell64 p w0 ⋆ cell (t := i32) (p + 8#64) w1 ⋆
      cell (t := i32) (p + 12#64) w2 ⋆ region (p + 24#64) (cap - 24) ⋆ R)) m :=
    sep_cast hm2 (by ac_rfl)
  have hm3 : ((fun f => ∃ w3 : BitVec 64, cell64 (p + 16#64) w3 f) ⋆
      (cell64 p w0 ⋆ cell (t := i32) (p + 8#64) w1 ⋆ cell (t := i32) (p + 12#64) w2 ⋆
       region (p + 24#64) (cap - 24) ⋆ R)) m :=
    sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf) hm3'
  rw [sep_ex_l] at hm3; obtain ⟨w3, hm3⟩ := hm3
  exact ⟨w0, w1, w2, w3, sep_cast hm3 (by ac_rfl)⟩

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
  rw [sep_ex_l] at hm1
  obtain ⟨xs, hm1⟩ := hm1
  rw [sep_pure_l] at hm1
  exact ⟨xs, hm1.1, sep_cast hm1.2 (by ac_rfl)⟩

/-! ## 2. Pure Boundary & Canonicality Theorems -/

public section

/-- `lkUnbox (lkBox n) = n` for all small naturals `n ≤ LK_MAX_SMALL_NAT = 2^63 - 1`. -/
theorem lkBox_unbox_small (n : BitVec 64) (hle : n.toNat ≤ lkMaxSmallNat) :
    lkUnbox (lkBox n) = n := by
  apply BitVec.eq_of_toNat_eq
  rw [lkUnbox_toNat, lkBox_toNat n hle]
  omega

/-- Every boxed scalar `lkBox n = (n << 1) | 1` has the scalar tag bit set. -/
theorem isTaggedScalar_lkBox (n : BitVec 64) : isTaggedScalar (lkBox n) = true := by
  unfold isTaggedScalar lkBox
  apply bne_iff_ne.mpr
  intro h
  have h0 := congrArg (fun x : BitVec 64 => x.getLsbD 0) h
  have h1 : (1#64 : BitVec 64).getLsbD 0 = true := by decide
  have hz : (0#64 : BitVec 64).getLsbD 0 = false := by decide
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, h1, hz,
    Bool.or_true, Bool.and_true] at h0
  exact Bool.noConfusion h0

/-- Every `n ≤ LK_MAX_SMALL_NAT = 2^63 - 1` is canonically denoted by `lkBox n`. -/
theorem lkNatDenotes_scalar_iff (H : LkHeapMap) (n : Nat) (hle : n ≤ lkMaxSmallNat) :
    LkNatDenotes H (lkBox (BitVec.ofNat 64 n)) n :=
  Or.inl ⟨hle, rfl⟩

/-- Canonical cross-representation ordering: any tagged scalar `Nat` is strictly smaller than any
heap `LkMpz` `Nat`, justifying O(1) `beq = 0` and `ble = 1 / 0` without touching the heap. -/
theorem lkNatDenotes_scalar_lt_mpz {H : LkHeapMap} {a b : BitVec 64} {na nb : Nat}
    (hHeap : ∀ p e, H p = some e → isTaggedScalar p = false)
    (ha : LkNatDenotes H a na) (haSc : isTaggedScalar a = true)
    (hb : LkNatDenotes H b nb) (hbMpz : isTaggedScalar b = false) :
    na < nb := by
  have hna : na ≤ lkMaxSmallNat := by
    rcases ha with ⟨hle, _⟩ | ⟨_, e, _, _, _, _, _, hHa, _⟩
    · exact hle
    · exfalso
      have hfl := hHeap a e hHa
      rw [haSc] at hfl
      exact Bool.noConfusion hfl
  have hnb : lkMaxSmallNat < nb := by
    rcases hb with ⟨_, rfl⟩ | ⟨hgt, _⟩
    · exfalso
      have htr := isTaggedScalar_lkBox (BitVec.ofNat 64 nb)
      rw [hbMpz] at htr
      exact Bool.noConfusion htr
    · exact hgt
  omega

/-! ## 3. Bridge Specifications (`lk_alloc_mpz_u64`, `lk_ln_to_nat`, Arith) -/

/-- Spatial footprint of one canonical `LkObj` `Nat` (`emp` for scalar `≤ 2^63 - 1`, or owned
24B `LkMpz` with non-zero top limb for `> 2^63 - 1`). -/
@[expose] def LkNatMem (o : BitVec 64) (n : Nat) : Mem 64 → Prop :=
  fun m =>
    if n ≤ lkMaxSmallNat then
      o = lkBox (BitVec.ofNat 64 n) ∧ emp m
    else
      ∃ (e : LkHeapObj) (mpAlloc mpSize : BitVec 32) (mpD : BitVec 64)
        (limbs : List (BitVec 64)) (limbCap : Nat),
        isTaggedScalar o = false ∧
        e.pay = .mpz mpAlloc mpSize mpD limbs limbCap ∧
        e.pay.Wf e.hdr e.cap ∧
        mpD ≠ 0#64 ∧
        limbs.length ≤ biMaxLimbs ∧
        lnLimbs n < biMaxLimbs ∧
        0 < limbs.length ∧
        limbs[limbs.length - 1]! ≠ 0#64 ∧
        limbsVal limbs = n ∧
        e.atPtr o m

/-- Spatial footprint of a pair of canonical `LkObj` `Nat`s supporting BOTH aliased (`a = b`,
same scalar or shared heap `LkMpz`) and disjoint (`LkNatMem a aVal ⋆ LkNatMem b bVal`) operands. -/
@[expose] def LkNatPairMem (a b : BitVec 64) (aVal bVal : Nat) : Mem 64 → Prop :=
  fun m =>
    (a = b ∧ aVal = bVal ∧ LkNatMem a aVal m) ∨
    (LkNatMem a aVal ⋆ LkNatMem b bVal) m

/-- `LkNatDenotes H o n` is functional in `n` (given heap pointers are not tagged scalars). -/
theorem lkNatDenotes_functional {H : LkHeapMap} {o : BitVec 64} {n1 n2 : Nat}
    (hHeap : ∀ p e, H p = some e → isTaggedScalar p = false)
    (h1 : LkNatDenotes H o n1) (h2 : LkNatDenotes H o n2) : n1 = n2 := by
  rcases h1 with ⟨hle1, rfl⟩ | ⟨hgt1, e1, _, _, _, ls1, _, hH1, _, hpay1, _, _, _, _, hval1⟩
  · rcases h2 with ⟨hle2, heq⟩ | ⟨_, e2, _, _, _, _, _, hH2, _⟩
    · have hu1 := lkBox_unbox_small (BitVec.ofNat 64 n1)
        (by rw [BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle1; omega)]; exact hle1)
      have hu2 := lkBox_unbox_small (BitVec.ofNat 64 n2)
        (by rw [BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle2; omega)]; exact hle2)
      have h3 := congrArg BitVec.toNat (hu1.symm.trans ((congrArg lkUnbox heq).trans hu2))
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle1; omega),
        Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hle2; omega)] at h3
      exact h3
    · have hsc := isTaggedScalar_lkBox (BitVec.ofNat 64 n1)
      rw [hHeap _ _ hH2] at hsc; exact Bool.noConfusion hsc
  · rcases h2 with ⟨_, heq⟩ | ⟨_, e2, _, _, _, ls2, _, hH2, _, hpay2, _, _, _, _, hval2⟩
    · have hsc := isTaggedScalar_lkBox (BitVec.ofNat 64 n2)
      rw [← heq, hHeap _ _ hH1] at hsc; exact Bool.noConfusion hsc
    · rw [hH1, Option.some.injEq] at hH2; subst hH2
      rw [hpay1] at hpay2; cases hpay2; rw [← hval1, ← hval2]

/-- Bridge from two-zone `lkHeapObjsMem H addrs` + `LkNatDenotes` (whether `a = b` aliased or
`a ≠ b` disjoint) into `LkNatPairMem a b aVal bVal ⋆ Rest`. -/
theorem lkHeapObjsMem_to_lkNatPairMem {H : LkHeapMap} {addrs : List (BitVec 64)}
    {a b : BitVec 64} {aVal bVal : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hnd : addrs.Nodup) (hdom : ∀ p, (∃ o, H p = some o) ↔ p ∈ addrs)
    (hwf : ∀ p o, H p = some o → isTaggedScalar p = false ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ ma ms md ls lc, o.pay = .mpz ma ms md ls lc →
        ls.length ≤ biMaxLimbs ∧ lnLimbs (limbsVal ls) < biMaxLimbs)
    (ha : LkNatDenotes H a aVal) (hb : LkNatDenotes H b bVal)
    (hm : (lkHeapObjsMem H addrs ⋆ F) m) :
    ∃ Rest : Mem 64 → Prop, (LkNatPairMem a b aVal bVal ⋆ Rest) m := by
  have hHeapSc : ∀ p e, H p = some e → isTaggedScalar p = false := fun p e h => (hwf p e h).1
  have mkOne : ∀ (o : BitVec 64) (n : Nat) (ps : List (BitVec 64)) (G : Mem 64 → Prop),
      ps.Nodup → (∀ q, (∃ e, H q = some e) ↔ q ∈ ps) → LkNatDenotes H o n →
      ∀ m0, (lkHeapObjsMem H ps ⋆ G) m0 →
      ∃ R1 : Mem 64 → Prop, (LkNatMem o n ⋆ R1) m0 := by
    intro o n ps G hndP hdomP hden m0 hm0
    rcases hden with ⟨hle, rfl⟩ |
      ⟨hgt, e, ma, ms, md, ls, lc, hHo, _, hpay, hmd, _, hpos, htop, hval⟩
    · refine ⟨lkHeapObjsMem H ps ⋆ G, ?_⟩
      unfold LkNatMem; simp only [hle, ↓reduceIte]; rw [sep_pure_l, emp_sep]; exact ⟨trivial, hm0⟩
    · have hmem := (hdomP o).mp ⟨e, hHo⟩
      have ⟨hsc, hwfPay, hlim⟩ := hwf o e hHo
      have ⟨hlenMax, hlnMax⟩ := hlim ma ms md ls lc hpay
      rw [lkHeapObjsMem_split_mem H hndP hmem hHo] at hm0
      refine ⟨lkHeapObjsMem H (ps.erase o) ⋆ G, ?_⟩
      have hnot : ¬ n ≤ lkMaxSmallNat := by omega
      unfold LkNatMem; simp only [hnot, ↓reduceIte]
      exact sep_mono (fun _ hf => ⟨e, ma, ms, md, ls, lc, hsc, hpay, hwfPay, hmd, hlenMax,
        by rwa [← hval], hpos, htop, hval, hf⟩) (sep_cast hm0 (by ac_rfl))
  by_cases hab : a = b
  · subst hab
    have hveq : aVal = bVal := lkNatDenotes_functional hHeapSc ha hb
    subst hveq
    obtain ⟨R1, h1⟩ := mkOne a aVal addrs F hnd hdom ha m hm
    exact ⟨R1, sep_mono (fun _ h => Or.inl ⟨rfl, rfl, h⟩) h1⟩
  · rcases ha with ⟨hleA, rfl⟩ |
      ⟨hgtA, eA, maA, msA, mdA, lsA, lcA, hHa, _, hpayA, hmdA, _, hposA, htopA, hvalA⟩
    · obtain ⟨R1, h1⟩ := mkOne b bVal addrs F hnd hdom hb m hm
      refine ⟨R1, sep_mono (fun _ h => Or.inr h) ?_⟩
      have hscA : (LkNatMem (lkBox (BitVec.ofNat 64 aVal)) aVal ⋆ (LkNatMem b bVal ⋆ R1)) m := by
        unfold LkNatMem; simp only [hleA, ↓reduceIte]; rw [sep_pure_l, emp_sep]; exact ⟨trivial, h1⟩
      exact sep_cast hscA (by ac_rfl)
    · have hmemA := (hdom a).mp ⟨eA, hHa⟩
      have ⟨hscA, hwfA, hlimA⟩ := hwf a eA hHa
      have ⟨hlenMaxA, hlnMaxA⟩ := hlimA maA msA mdA lsA lcA hpayA
      rw [lkHeapObjsMem_split_mem H hnd hmemA hHa] at hm
      have hnotA : ¬ aVal ≤ lkMaxSmallNat := by omega
      have hA_mem : (LkNatMem a aVal ⋆ (lkHeapObjsMem H (addrs.erase a) ⋆ F)) m := by
        unfold LkNatMem; simp only [hnotA, ↓reduceIte]
        exact sep_mono (fun _ hf => ⟨eA, maA, msA, mdA, lsA, lcA, hscA, hpayA, hwfA, hmdA,
          hlenMaxA, by rwa [← hvalA], hposA, htopA, hvalA, hf⟩) (sep_cast hm (by ac_rfl))
      rcases hb with ⟨hleB, rfl⟩ |
        ⟨hgtB, eB, maB, msB, mdB, lsB, lcB, hHb, _, hpayB, hmdB, _, hposB, htopB, hvalB⟩
      · refine ⟨lkHeapObjsMem H (addrs.erase a) ⋆ F, sep_mono (fun _ h => Or.inr h) ?_⟩
        have hscB : (LkNatMem (lkBox (BitVec.ofNat 64 bVal)) bVal ⋆
            (LkNatMem a aVal ⋆ (lkHeapObjsMem H (addrs.erase a) ⋆ F))) m := by
          unfold LkNatMem; simp only [hleB, ↓reduceIte]; rw [sep_pure_l, emp_sep]
          exact ⟨trivial, hA_mem⟩
        exact sep_cast hscB (by ac_rfl)
      · have hmemB : b ∈ addrs.erase a :=
          (List.mem_erase_of_ne (Ne.symm hab)).mpr ((hdom b).mp ⟨eB, hHb⟩)
        have ⟨hscB, hwfB, hlimB⟩ := hwf b eB hHb
        have ⟨hlenMaxB, hlnMaxB⟩ := hlimB maB msB mdB lsB lcB hpayB
        rw [lkHeapObjsMem_split_mem H (List.Nodup.erase a hnd) hmemB hHb] at hA_mem
        have hnotB : ¬ bVal ≤ lkMaxSmallNat := by omega
        refine ⟨lkHeapObjsMem H ((addrs.erase a).erase b) ⋆ F, sep_mono (fun _ h => Or.inr h) ?_⟩
        have hB_mem : (LkNatMem b bVal ⋆
            (LkNatMem a aVal ⋆ (lkHeapObjsMem H ((addrs.erase a).erase b) ⋆ F))) m := by
          have hA_re : (eB.atPtr b ⋆
              (LkNatMem a aVal ⋆ (lkHeapObjsMem H ((addrs.erase a).erase b) ⋆ F))) m :=
            sep_cast hA_mem (by ac_rfl)
          unfold LkNatMem; simp only [hnotB, ↓reduceIte]
          exact sep_mono (fun _ hf => ⟨eB, maB, msB, mdB, lsB, lcB, hscB, hpayB, hwfB, hmdB,
            hlenMaxB, by rwa [← hvalB], hposB, htopB, hvalB, hf⟩) hA_re
        exact sep_cast hB_mem (by ac_rfl)

/-- Unified postcondition for functions producing a canonical `LkObj` `Nat` (`lk_ln_to_nat`,
`lk_nat_succ`, `lk_nat_add`): inline `lkBox resVal` when `resVal ≤ 2^63 - 1`, else either OOM
(`0#64`) or a freshly allocated canonical 24B `LkMpz` (`m_tag = 250`) denoting `resVal`. -/
@[expose] def LkNatOut (rt : BitVec 64) (regs : List RegionEntry) (live : AllocMap)
    (rm : LkRtMeta) (resVal : Nat) (p : BitVec 64) (F : Mem 64 → Prop) (m' : Mem 64) : Prop :=
  if resVal ≤ lkMaxSmallNat then
    p = lkBox (BitVec.ofNat 64 resVal) ∧
    (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ F) m'
  else
    (p = 0#64 ∧
     ∃ regs', SameRegionsGeom regs regs' ∧
       (MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆ F) m') ∨
    (∃ (regs' : List RegionEntry) (lp : BitVec 64) (limbs : List (BitVec 64))
       (lcap zcap : Nat),
       SameRegionsGeom regs regs' ∧
       p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
       lp ≠ 0#64 ∧ lp ≠ p ∧ lp.toNat % 16 = 0 ∧
       limbs.length = lnLimbs resVal ∧
       0 < limbs.length ∧
       limbs[limbs.length - 1]! ≠ 0#64 ∧
       limbsVal limbs = resVal ∧
       limbs.length * 8 ≤ lcap ∧ 24 ≤ zcap ∧ live lp = none ∧ live p = none ∧
       (MultiHeapInv rt regs' ((live.insert lp lcap).insert p zcap) ⋆
        lkRtMetaMem rt
          { rm with
              liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat
              liveMpzLimbs := (BitVec.ofNat 64 rm.liveMpzLimbs + 1#64).toNat } ⋆
        LkHeapObj.atPtr p
          { hdr := lkMkMpzHdr, cap := zcap
            pay := .mpz (BitVec.ofNat 32 limbs.length)
                     (BitVec.ofNat 32 limbs.length) lp limbs lcap } ⋆ F) m')

/-- `lk_alloc_mpz_u64(rt, val)`: allocates a 1-limb 24B `LkMpz` (`m_tag = 250`, `mp_alloc = 1`,
`mp_size = 1`, `mp_d[0] = val`), bumping `live_objs` & `live_mpz_limbs`, and freeing `lp` on OOM.
-/
@[expose] def lkAllocMpzU64Spec : Spec [i64, i64] [i64] :=
  fun (rt, val, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      ∀ p m',
        ((p = 0#64 ∧
          ∃ regs', SameRegionsGeom regs regs' ∧
            (MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆ R) m') ∨
         (∃ (regs' : List RegionEntry) (lp : BitVec 64) (lcap zcap : Nat),
            SameRegionsGeom regs regs' ∧
            p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
            lp ≠ 0#64 ∧ lp ≠ p ∧ lp.toNat % 16 = 0 ∧
            8 ≤ lcap ∧ 24 ≤ zcap ∧ live lp = none ∧ live p = none ∧
            (MultiHeapInv rt regs' ((live.insert lp lcap).insert p zcap) ⋆
             lkRtMetaMem rt
               { rm with
                   liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat
                   liveMpzLimbs := (BitVec.ofNat 64 rm.liveMpzLimbs + 1#64).toNat } ⋆
             LkHeapObj.atPtr p
               { hdr := lkMkMpzHdr, cap := zcap
                 pay := .mpz 1#32 1#32 lp [val] lcap } ⋆ R) m')) →
        Q (p, ()) m'

/-- `lk_ln_to_nat(rt, pool, h)`: bridges `LeanNat.Denotes st h nVal` back to canonical `LkObj`
`Nat` (`lkBox nVal` if `nVal ≤ 2^63 - 1`, else 24B `LkMpz` with `limbsVal limbs = nVal`). -/
@[expose] def lkLnToNatSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, pool, h, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (st : PoolState) (nVal : Nat) (R : Mem 64 → Prop),
      st.Wf ∧
      LeanNat.Denotes st h nVal ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ BiPool.At pool st ⋆ R) m ∧
      ∀ p m',
        LkNatOut rt regs live rm nVal p (BiPool.At pool st ⋆ R) m' →
        Q (p, ()) m'

/-- `lk_nat_beq(pool, a, b) -> (aVal = bVal ? 1 : 0)` across all scalar/mpz combinations,
allocation-free (`0` `BiPool` usage, never OOMs) and supporting aliased `a = b`. -/
@[expose] def lkNatBeqSpec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, a, b, ()) m Q _ =>
    ∃ (aVal bVal : Nat) (R : Mem 64 → Prop),
      (LkNatPairMem a b aVal bVal ⋆ R) m ∧
      Q (if aVal = bVal then 1#64 else 0#64, ()) m

/-- `lk_nat_ble(pool, a, b) -> (aVal ≤ bVal ? 1 : 0)` across all scalar/mpz combinations,
allocation-free (`0` `BiPool` usage, never OOMs) and supporting aliased `a = b`. -/
@[expose] def lkNatBleSpec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, a, b, ()) m Q _ =>
    ∃ (aVal bVal : Nat) (R : Mem 64 → Prop),
      (LkNatPairMem a b aVal bVal ⋆ R) m ∧
      Q (if aVal ≤ bVal then 1#64 else 0#64, ()) m

/-- `lk_nat_succ(rt, pool, a) -> canonical LkObj(aVal + 1)` including `(2^63 - 1) + 1 -> 2^63`. -/
@[expose] def lkNatSuccSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, pool, a, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (st : PoolState) (aVal : Nat) (R : Mem 64 → Prop),
      st.Wf ∧
      lnLimbs aVal ≤ biOpLimbLimit ∧
      2 * lnLimbs aVal + 4 ≤ st.freeLimbs ∧
      2 * lnLimbs aVal + 3 ≤ st.scratch.length ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ BiPool.At pool st ⋆
       LkNatMem a aVal ⋆ R) m ∧
      ∀ p st' m',
        st'.Wf → st.Extends st' →
        LkNatOut rt regs live rm (aVal + 1) p (BiPool.At pool st' ⋆ LkNatMem a aVal ⋆ R) m' →
        Q (p, ()) m'

/-- `lk_nat_add(rt, pool, a, b) -> canonical LkObj(aVal + bVal)` across all scalar/mpz cases,
supporting BOTH aliased (`a = b`) and disjoint (`a ≠ b`) operands via `LkNatPairMem`. -/
@[expose] def lkNatAddSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, pool, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (st : PoolState) (aVal bVal : Nat) (R : Mem 64 → Prop),
      let na := lnLimbs aVal
      let nb := lnLimbs bVal
      let maxn := max na nb
      st.Wf ∧
      na ≤ biOpLimbLimit ∧ nb ≤ biOpLimbLimit ∧
      na + nb + maxn + 6 ≤ st.freeLimbs ∧
      na + nb + maxn + 1 ≤ st.scratch.length ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ BiPool.At pool st ⋆
       LkNatPairMem a b aVal bVal ⋆ R) m ∧
      ∀ p st' m',
        st'.Wf → st.Extends st' →
        LkNatOut rt regs live rm (aVal + bVal) p
          (BiPool.At pool st' ⋆ LkNatPairMem a b aVal bVal ⋆ R) m' →
        Q (p, ()) m'

theorem lkAllocMpzU64Spec_xfree : lkAllocMpzU64Spec.XFree := by xfree
theorem lkLnToNatSpec_xfree : lkLnToNatSpec.XFree := by xfree
theorem lkNatBeqSpec_xfree : lkNatBeqSpec.XFree := by xfree
theorem lkNatBleSpec_xfree : lkNatBleSpec.XFree := by xfree
theorem lkNatSuccSpec_xfree : lkNatSuccSpec.XFree := by xfree
theorem lkNatAddSpec_xfree : lkNatAddSpec.XFree := by xfree

end

/-! ## 4. Private Helper Lemmas for `LkNatMem` & `lk_nat_to_ln` -/

private theorem lkNatOut_cast {rt : BitVec 64} {regs : List RegionEntry} {live : AllocMap}
    {rm : LkRtMeta} {resVal : Nat} {p : BitVec 64} {F F' : Mem 64 → Prop} {m' : Mem 64}
    (h : F = F') (ho : LkNatOut rt regs live rm resVal p F m') :
    LkNatOut rt regs live rm resVal p F' m' :=
  h ▸ ho

private theorem lkNatMem_scalar_props {o : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hle : n ≤ lkMaxSmallNat) (hm : (LkNatMem o n ⋆ R) m) :
    o = lkBox (BitVec.ofNat 64 n) ∧ isTaggedScalar o = true ∧
    (lkUnbox o).toNat = n ∧ R m := by
  unfold LkNatMem at hm
  simp only [hle, ↓reduceIte] at hm
  rw [sep_pure_l, emp_sep] at hm
  obtain ⟨rfl, hR⟩ := hm
  have hsc := isTaggedScalar_lkBox (BitVec.ofNat 64 n)
  have hlt : n < 2 ^ 64 := by unfold lkMaxSmallNat at hle; omega
  have hbv : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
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
      limbs.length ≤ biMaxLimbs ∧
      lnLimbs n < biMaxLimbs ∧
      0 < limbs.length ∧
      limbs[limbs.length - 1]! ≠ 0#64 ∧
      limbsVal limbs = n ∧
      (e.atPtr o ⋆ R) m := by
  have hnot : ¬ n ≤ lkMaxSmallNat := by omega
  unfold LkNatMem at hm
  simp only [hnot, ↓reduceIte] at hm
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
    (hmpD : mpD ≠ 0#64) (hlenMax : limbs.length ≤ biMaxLimbs) (hlim : lnLimbs n < biMaxLimbs)
    (hpos : 0 < limbs.length) (htop : limbs[limbs.length - 1]! ≠ 0#64)
    (hval : limbsVal limbs = n) (hm : (e.atPtr o ⋆ R) m) :
    (LkNatMem o n ⋆ R) m := by
  have hnot : ¬ n ≤ lkMaxSmallNat := by omega
  unfold LkNatMem
  simp only [hnot, ↓reduceIte]
  exact sep_mono (fun f hf =>
    ⟨e, mpAlloc, mpSize, mpD, limbs, limbCap, hsc, hpay, hwf, hmpD, hlenMax, hlim, hpos, htop,
      hval, hf⟩) hm

private theorem lkNatToLn_of_mem {pool o : BitVec 64} {st : PoolState} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hfree : lnLimbs n + 2 ≤ st.freeLimbs)
    (hm : (BiPool.At pool st ⋆ LkNatMem o n ⋆ R) m)
    (hk : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + lnLimbs n + 2 →
      res ≠ 0#64 → LeanNat.Denotes st' res n →
      (BiPool.At pool st' ⋆ LkNatMem o n ⋆ R) m' → Q (res, ()) m') :
    lkNatToLnSpec (pool, o, ()) m Q X := by
  by_cases hle : n ≤ lkMaxSmallNat
  · obtain ⟨hoEq, hsc, hunbox, hRest⟩ :=
      lkNatMem_scalar_props (o := o) (R := BiPool.At pool st ⋆ R) hle (sep_cast hm (by ac_rfl))
    unfold lkNatToLnSpec
    simp only [hsc, ↓reduceIte]
    refine ⟨st, R, hwf, by omega, hRest, fun res st' m' hwf' hExt hlen' hne' hden' hm' => ?_⟩
    rw [hunbox] at hden'
    refine hk res st' m' hwf' hExt (by omega) hne' hden' ?_
    have hmNat : (LkNatMem o n ⋆ (BiPool.At pool st' ⋆ R)) m' := by
      unfold LkNatMem
      simp only [hle, ↓reduceIte]
      rw [sep_pure_l, emp_sep]
      exact ⟨hoEq, hm'⟩
    exact sep_cast hmNat (by ac_rfl)
  · have hgt : lkMaxSmallNat < n := by omega
    obtain ⟨e, mpAlloc, mpSize, mpD, limbs, limbCap, hsc, hpay, hwfPay, hmpD, hlenMax, hlim,
      hpos, htop, hval, hRest⟩ :=
      lkNatMem_mpz_props (o := o) (R := BiPool.At pool st ⋆ R) hgt (sep_cast hm (by ac_rfl))
    unfold lkNatToLnSpec
    simp only [hsc, Bool.false_eq_true, ↓reduceIte]
    refine ⟨st, e, mpAlloc, mpSize, mpD, limbs, limbCap, R, hwf, hpay, hwfPay, hmpD, hlenMax,
      by rwa [hval], by rw [hval]; omega, sep_cast hRest (by ac_rfl),
      fun res st' m' hwf' hExt hlen' hne' hden' hm' => ?_⟩
    rw [hval] at hlen' hden'
    refine hk res st' m' hwf' hExt (by omega) hne' hden' ?_
    exact sep_cast
      (lkNatMem_of_mpz (R := BiPool.At pool st' ⋆ R) hgt hsc hpay hwfPay hmpD hlenMax hlim hpos
        htop hval (sep_cast hm' (by ac_rfl)))
      (by ac_rfl)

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

private theorem lkNatPairMem_to_ln_left {pool a b : BitVec 64} {st : PoolState} {aVal bVal : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hfree : lnLimbs aVal + 2 ≤ st.freeLimbs)
    (hm : (BiPool.At pool st ⋆ LkNatPairMem a b aVal bVal ⋆ R) m)
    (hk : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + lnLimbs aVal + 2 →
      res ≠ 0#64 → LeanNat.Denotes st' res aVal →
      (BiPool.At pool st' ⋆ LkNatPairMem a b aVal bVal ⋆ R) m' → Q (res, ()) m') :
    lkNatToLnSpec (pool, a, ()) m Q X := by
  have hm0 := sep_or_l.mp (sep_cast hm (by ac_rfl) :
    (LkNatPairMem a b aVal bVal ⋆ (BiPool.At pool st ⋆ R)) m)
  rcases hm0 with hAlias | hDisj
  · rw [sep_pure_l, sep_pure_l] at hAlias
    obtain ⟨hab, hveq, hmA⟩ := hAlias
    refine lkNatToLn_of_mem (R := R) hwf hfree (sep_cast hmA (by ac_rfl))
      fun res st' m' hwf' hExt hlen' hne' hden' hm' =>
        hk res st' m' hwf' hExt hlen' hne' hden' ?_
    have hback : (LkNatPairMem a b aVal bVal ⋆ (BiPool.At pool st' ⋆ R)) m' :=
      sep_mono (fun _ h => Or.inl ⟨hab, hveq, h⟩) (sep_cast hm' (by ac_rfl))
    exact sep_cast hback (by ac_rfl)
  · refine lkNatToLn_of_mem (R := LkNatMem b bVal ⋆ R) hwf hfree (sep_cast hDisj (by ac_rfl))
      fun res st' m' hwf' hExt hlen' hne' hden' hm' =>
        hk res st' m' hwf' hExt hlen' hne' hden' ?_
    have hback : (LkNatPairMem a b aVal bVal ⋆ (BiPool.At pool st' ⋆ R)) m' :=
      sep_mono (fun _ h => Or.inr h) (sep_cast hm' (by ac_rfl))
    exact sep_cast hback (by ac_rfl)

private theorem lkNatPairMem_to_ln_right {pool a b : BitVec 64} {st : PoolState} {aVal bVal : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (hfree : lnLimbs bVal + 2 ≤ st.freeLimbs)
    (hm : (BiPool.At pool st ⋆ LkNatPairMem a b aVal bVal ⋆ R) m)
    (hk : ∀ res st' m',
      st'.Wf → st.Extends st' → st'.len ≤ st.len + lnLimbs bVal + 2 →
      res ≠ 0#64 → LeanNat.Denotes st' res bVal →
      (BiPool.At pool st' ⋆ LkNatPairMem a b aVal bVal ⋆ R) m' → Q (res, ()) m') :
    lkNatToLnSpec (pool, b, ()) m Q X := by
  have hm0 := sep_or_l.mp (sep_cast hm (by ac_rfl) :
    (LkNatPairMem a b aVal bVal ⋆ (BiPool.At pool st ⋆ R)) m)
  rcases hm0 with hAlias | hDisj
  · rw [sep_pure_l, sep_pure_l] at hAlias
    obtain ⟨hab, hveq, hmA⟩ := hAlias
    subst hab; subst hveq
    refine lkNatToLn_of_mem (R := R) hwf hfree (sep_cast hmA (by ac_rfl))
      fun res st' m' hwf' hExt hlen' hne' hden' hm' =>
        hk res st' m' hwf' hExt hlen' hne' hden' ?_
    have hback : (LkNatPairMem a a aVal aVal ⋆ (BiPool.At pool st' ⋆ R)) m' :=
      sep_mono (fun _ h => Or.inl ⟨rfl, rfl, h⟩) (sep_cast hm' (by ac_rfl))
    exact sep_cast hback (by ac_rfl)
  · refine lkNatToLn_of_mem (R := LkNatMem a aVal ⋆ R) hwf hfree (sep_cast hDisj (by ac_rfl))
      fun res st' m' hwf' hExt hlen' hne' hden' hm' =>
        hk res st' m' hwf' hExt hlen' hne' hden' ?_
    have hback : (LkNatPairMem a b aVal bVal ⋆ (BiPool.At pool st' ⋆ R)) m' :=
      sep_mono (fun _ h => Or.inr h) (sep_cast hm' (by ac_rfl))
    exact sep_cast hback (by ac_rfl)

private theorem limbsVal_inj_of_len_eq : ∀ {xs ys : List (BitVec 64)},
    xs.length = ys.length → limbsVal xs = limbsVal ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hval => by
      simp only [limbsVal] at hval
      have hx := x.isLt; have hy := y.isLt
      have hxy : x = y := BitVec.eq_of_toNat_eq (by omega)
      have htail : limbsVal xs = limbsVal ys := by omega
      rw [hxy, limbsVal_inj_of_len_eq (by simpa using hlen) htail]

private theorem limbsVal_lt_of_len_lt {xs ys : List (BitVec 64)}
    (hlt : xs.length < ys.length) (htop : ys[ys.length - 1]! ≠ 0#64) :
    limbsVal xs < limbsVal ys := by
  have hne : ys ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast : ys.getLast hne ≠ 0#64 := by
    rw [List.getLast_eq_getElem]
    simpa [getElem!_pos ys (ys.length - 1) (by omega)] using htop
  have h1 := limbsVal_lt_pow xs
  have h2 := limbsVal_ge_pow_of_nonzero_last hne hlast
  have h3 : 2 ^ (64 * xs.length) ≤ 2 ^ (64 * (ys.length - 1)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem limbsVal_take_lt_of_hi_eq {xs ys : List (BitVec 64)} {k : Nat}
    (hlen : xs.length = ys.length) (hk : k < xs.length)
    (hlt : xs[k].toNat < (ys[k]'(by omega)).toNat) :
    ∀ m, k + 1 ≤ m → (hm_le : m ≤ xs.length) →
      (∀ j, k < j → (hj : j < m) → xs[j]'(by omega) = ys[j]'(by omega)) →
      limbsVal (xs.take m) < limbsVal (ys.take m) := by
  intro m hm_ge hm_le heq
  induction m with
  | zero => omega
  | succ m ih =>
      by_cases hkm : m = k
      · subst hkm
        rw [limbsVal_take_succ hk, limbsVal_take_succ (by omega : m < ys.length)]
        have hlt_lo := limbsVal_take_lt_pow xs m
        have hmul : 2 ^ (64 * m) * (xs[m].toNat + 1) ≤ 2 ^ (64 * m) * (ys[m]'(by omega)).toNat :=
          Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
      · have ih' := ih (by omega) (by omega) (fun j h1 h2 => heq j h1 (by omega))
        rw [limbsVal_take_succ (by omega : m < xs.length),
          limbsVal_take_succ (by omega : m < ys.length), heq m (by omega) (by omega)]
        omega

private theorem limbsVal_lt_of_hi_eq {xs ys : List (BitVec 64)} {k : Nat}
    (hlen : xs.length = ys.length) (hk : k < xs.length)
    (hlt : xs[k].toNat < (ys[k]'(by omega)).toNat)
    (heq : ∀ j, k < j → (hj : j < xs.length) → xs[j]'(by omega) = ys[j]'(by omega)) :
    limbsVal xs < limbsVal ys := by
  have h := limbsVal_take_lt_of_hi_eq hlen hk hlt xs.length (by omega) (Nat.le_refl _) heq
  rwa [List.take_length, hlen, List.take_length] at h

private theorem lkNatMem_disjoint_eq_val {a : BitVec 64} {aVal bVal : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (LkNatMem a aVal ⋆ LkNatMem a bVal ⋆ R) m) : aVal = bVal := by
  by_cases ha : aVal ≤ lkMaxSmallNat
  · obtain ⟨haEq, haSc, haU, _⟩ :=
      lkNatMem_scalar_props (o := a) (n := aVal) (R := LkNatMem a bVal ⋆ R) ha
        (sep_cast hm (by ac_rfl))
    by_cases hb : bVal ≤ lkMaxSmallNat
    · obtain ⟨_, _, hbU, _⟩ :=
        lkNatMem_scalar_props (o := a) (n := bVal) (R := LkNatMem a aVal ⋆ R) hb
          (sep_cast hm (by ac_rfl))
      omega
    · obtain ⟨_, _, _, _, _, _, hbSc, _⟩ :=
        lkNatMem_mpz_props (o := a) (n := bVal) (R := LkNatMem a aVal ⋆ R) (by omega)
          (sep_cast hm (by ac_rfl))
      rw [haSc] at hbSc; exact Bool.noConfusion hbSc
  · obtain ⟨eA, _, _, _, _, _, haSc, _, _, _, _, _, _, _, _, hmA⟩ :=
      lkNatMem_mpz_props (o := a) (n := aVal) (R := LkNatMem a bVal ⋆ R) (by omega)
        (sep_cast hm (by ac_rfl))
    by_cases hb : bVal ≤ lkMaxSmallNat
    · obtain ⟨_, hbSc, _, _⟩ :=
        lkNatMem_scalar_props (o := a) (n := bVal) (R := eA.atPtr a ⋆ R) hb
          (sep_cast hmA (by ac_rfl))
      rw [haSc] at hbSc; exact Bool.noConfusion hbSc
    · obtain ⟨eB, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmB⟩ :=
        lkNatMem_mpz_props (o := a) (n := bVal) (R := eA.atPtr a ⋆ R) (by omega)
          (sep_cast hmA (by ac_rfl))
      exfalso
      exact sep_disjoint_mem_ne (sep_cast hmB (by ac_rfl) :
        (eA.atPtr a ⋆ (eB.atPtr a ⋆ R)) m)
        (fun _ h => sep_mem_of_left h (fun _ => cell64_mem_base))
        (fun _ h => sep_mem_of_left h (fun _ h2 => sep_mem_of_left h2 (fun _ => cell64_mem_base)))
        rfl

private theorem loadVal_mpz_limbs {e : LkHeapObj} {p : BitVec 64} {ma ms : BitVec 32}
    {md : BitVec 64} {ls : List (BitVec 64)} {lc : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hpay : e.pay = .mpz ma ms md ls lc) (hmd : md ≠ 0#64)
    (hm : (e.atPtr p ⋆ F) m) {i : Nat} (hi : i < ls.length) :
    loadVal m i64 (md + BitVec.ofNat 64 (8 * i)) = some ls[i] := by
  unfold LkHeapObj.atPtr at hm; rw [hpay] at hm
  unfold LkObjPayload.atPtr at hm; simp only [hmd, ↓reduceIte] at hm
  exact loadVal_array64 (R := LeanObjHdr.bytesRep.atPtr p e.hdr ⋆ cell (t := i32) (p + 8#64) ma ⋆
    cell (t := i32) (p + 12#64) ms ⋆ cell64 (p + 16#64) md ⋆ region (p + 24#64) (e.cap - 24) ⋆
    region (md + BitVec.ofNat 64 (ls.length * 8)) (lc - ls.length * 8) ⋆ F) hi
    (by framecalc using hm)

/-! ## 5. Core `MpzBridge` FrameCalc WP Proofs -/

public section

theorem lk_alloc_mpz_u64_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkAllocMpzU64Spec xs m Q X → Func.wp Γ lk_alloc_mpz_u64.body xs m Q X := by
  rintro ⟨rt, val, ⟨⟩⟩ m Q X ⟨regs, live, rm, R, hm, hQ⟩
  dsimp only [Func.wp, lk_alloc_mpz_u64, lk_alloc_mpz_u64_body]
  refine wp_call_spec hMalloc ?_
  dsimp only [vals, Arg.val]
  refine ⟨regs, live, lkRtMetaMem rt rm ⋆ R, by framecalc using hm, ?_⟩
  rintro lp m1 (⟨rfl, _, hm1⟩ |
    ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, h8le, _, _, _, hlpFit, hlpNone, hm1⟩)
  · sym =>
      fsteps
      ftactic =>
        exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, sep_cast hm1 (by ac_rfl)⟩
  · sym =>
      fsteps
      ftactic =>
        refine wp_call_spec hMalloc ?_
        dsimp only [vals, Arg.val]
        refine ⟨regs1, AllocMap.insert live lp lcap, region lp lcap ⋆ lkRtMetaMem rt rm ⋆ R,
          by framecalc using hm1, ?_⟩
        rintro zp m2 (⟨rfl, _, hm2⟩ |
          ⟨regs2, zcap, hgeom2, hzpNe, hzpMod, h24le, _, _, _, hzpFit, hzpNone, hm2⟩)
        · sym =>
            fsteps
            ftactic =>
              refine wp_call_spec hFree ?_
              dsimp only [vals, Arg.val]
              refine ⟨regs1, AllocMap.insert live lp lcap, lkRtMetaMem rt rm ⋆ R, ?_⟩
              simp only [hlpNe, ↓reduceIte]
              refine ⟨lcap, AllocMap.insert_self live lp lcap, by framecalc using hm2, ?_⟩
              intro regs2 m3 hgeom2 hm3
              dsimp only [wp]
              rw [AllocMap.erase_insert_of_none hlpNone] at hm3
              exact hQ 0#64 m3
                (Or.inl ⟨rfl, regs2, sameRegionsGeom_trans hgeom1 hgeom2, sep_cast hm3 (by ac_rfl)⟩)
        · have hlpNeZp : lp ≠ zp := fun heq => by
            subst heq; rw [AllocMap.insert_self] at hzpNone; nomatch hzpNone
          have hzpNoneLive : live zp = none := by
            rwa [AllocMap.insert_ne live (Ne.symm hlpNeZp)] at hzpNone
          have hzpSc : isTaggedScalar zp = false := isTaggedScalar_of_mod16 hzpMod
          obtain ⟨lv0, hm2a⟩ :=
            region_split_u64 (p := lp) (cap := lcap)
              (R := MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live lp lcap) zp zcap) ⋆
                region zp zcap ⋆ lkRtMetaMem rt rm ⋆ R)
              h8le (by omega) (sep_cast hm2 (by ac_rfl))
          obtain ⟨zw0, zw1, zw2, zw3, hm2b⟩ :=
            region_split_mpz_hdr (p := zp) (cap := zcap)
              (R := MultiHeapInv rt regs2 (AllocMap.insert (AllocMap.insert live lp lcap) zp zcap) ⋆
                cell64 lp lv0 ⋆ region (lp + 8#64) (lcap - 8) ⋆ lkRtMetaMem rt rm ⋆ R)
              h24le (by omega) (sep_cast hm2a (by ac_rfl))
          clear hm2 hm2a
          unfold lkRtMetaMem at hm2b
          sym =>
            fsteps
            ftactic =>
              rename_i m3 hm3
              refine Or.inr ⟨regs2, lp, lcap, zcap,
                sameRegionsGeom_trans hgeom1 hgeom2,
                hzpNe, hzpSc, hzpMod, hlpNe, hlpNeZp, hlpMod,
                h8le, h24le, hlpNone, hzpNoneLive, ?_⟩
              unfold lkRtMetaMem LkHeapObj.atPtr LkObjPayload.atPtr
              rw [LeanObjHdr.bytesRep_atPtr_eq_cell64, lkMkMpzHdr_toWord]
              simp only [hlpNe, ↓reduceIte, BitVec.ofNat_toNat, List.length_singleton,
                Nat.one_mul, array64_cons, array64_nil]
              framecalc using hm3

theorem lk_nat_from_u64_wp (Γ : Env)
    (hAlloc : Γ.Has "lk_alloc_mpz_u64" lkAllocMpzU64Spec) :
    ∀ xs m Q X, lkNatFromU64Spec xs m Q X → Func.wp Γ lk_nat_from_u64.body xs m Q X := by
  rintro ⟨rt, n, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, lk_nat_from_u64, lk_nat_from_u64_body]
  unfold lkNatFromU64Spec at hspec
  sym =>
    fsteps
    · ftactic =>
        have hle : n.toNat ≤ lkMaxSmallNat := by unfold lkMaxSmallNat; c0_grind
        simp only [hle, ↓reduceIte] at hspec
        change Q ((n <<< (1 : BitVec 64)) ||| (1 : BitVec 64), ()) m
        rw [bv64_shl1_or1_eq_lkBox]; exact hspec
    · ftactic =>
        have hgt : ¬ n.toNat ≤ lkMaxSmallNat := by unfold lkMaxSmallNat; c0_grind
        simp only [hgt, ↓reduceIte] at hspec
        refine wp_call_spec hAlloc ?_
        dsimp only [vals, Arg.val]
        exact hspec

theorem lk_nat_to_u64_sat_wp (Γ : Env) :
    ∀ xs m Q X, lkNatToU64SatSpec xs m Q X → Func.wp Γ lk_nat_to_u64_sat.body xs m Q X := by
  rintro ⟨o, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, lk_nat_to_u64_sat, lk_nat_to_u64_sat_body]
  unfold lkNatToU64SatSpec at hspec
  by_cases hs : isTaggedScalar o = true
  · simp only [hs, ↓reduceIte] at hspec
    have hodd : (o &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hs
    sym =>
      fsteps
  · simp only [hs] at hspec
    have hev : (o &&& 1#64) = 0#64 :=
      and_one_eq_zero_of_not_scalar (Bool.eq_false_iff.mpr hs)
    obtain ⟨e, mpAlloc, mpSize, mpD, limbs, limbCap, R, hpay, hwf, hmpD, hpos, htop, hm, hQ⟩ :=
      hspec
    have hsz : mpSize.toNat = limbs.length := by
      rw [hpay] at hwf; exact (hwf.2.2.2.2 hmpD).1
    unfold LkHeapObj.atPtr at hm
    rw [hpay] at hm
    unfold LkObjPayload.atPtr at hm
    simp only [hmpD, ↓reduceIte] at hm
    sym =>
      fsteps
      · ftactic =>
          have hsz1 : mpSize = 1#32 := by assumption
          have hlen1 : limbs.length = 1 := by rw [← hsz, hsz1]; rfl
          rcases limbs with _ | ⟨l0, _ | _⟩
          · simp at hlen1
          · have hsat : lnToU64Sat (limbsVal [l0]) = l0 := by
              rw [limbsVal_singleton]
              simp [lnToU64Sat, l0.isLt]
            rw [hsat] at hQ
            exact hQ
          · simp at hlen1
      · ftactic =>
          have hszNe1 : mpSize ≠ 1#32 := by assumption
          have hlenGe2 : 2 ≤ limbs.length := by
            by_cases h1 : limbs.length = 1
            · exact absurd (BitVec.eq_of_toNat_eq (by rw [hsz, h1]; rfl)) hszNe1
            · omega
          have hne : limbs ≠ [] := List.ne_nil_of_length_pos hpos
          have hlast : limbs.getLast hne ≠ 0#64 := by
            rw [List.getLast_eq_getElem]
            simpa [getElem!_pos limbs (limbs.length - 1) (by omega)] using htop
          have hge := limbsVal_ge_pow_of_nonzero_last hne hlast
          have hpow : 2 ^ 64 ≤ 2 ^ (64 * (limbs.length - 1)) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have hsat : lnToU64Sat (limbsVal limbs) = 0xFFFFFFFFFFFFFFFF#64 := by
            unfold lnToU64Sat
            simp [show ¬ limbsVal limbs < 2 ^ 64 by omega]
          rw [hsat] at hQ
          exact hQ

theorem lk_nat_to_ln_wp (Γ : Env)
    (hFromU64 : Γ.Has "ln_from_u64" lnFromU64Spec)
    (hFromLimbs : Γ.Has "ln_from_le_limbs" lnFromLeLimbsSpec) :
    ∀ xs m Q X, lkNatToLnSpec xs m Q X → Func.wp Γ lk_nat_to_ln.body xs m Q X := by
  rintro ⟨pool, o, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, lk_nat_to_ln, lk_nat_to_ln_body]
  unfold lkNatToLnSpec at hspec
  by_cases hs : isTaggedScalar o = true
  · simp only [hs, ↓reduceIte] at hspec
    have hodd : (o &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hs
    sym =>
      fsteps
      ftactic =>
        refine wp_call_spec hFromU64 ?_
        dsimp only [vals, Arg.val]
        change lnFromU64Spec (pool, lkUnbox o, ()) m _ X
        exact hspec
  · simp only [hs] at hspec
    have hev : (o &&& 1#64) = 0#64 :=
      and_one_eq_zero_of_not_scalar (Bool.eq_false_iff.mpr hs)
    obtain ⟨st, e, mpAlloc, mpSize, mpD, limbs, limbCap, R, hwfSt, hpay, hwfPay, hmpD,
      hlenMax, hlimMax, hfree, hm, hQ⟩ := hspec
    have hsz : mpSize.toNat = limbs.length := by
      rw [hpay] at hwfPay; exact (hwfPay.2.2.2.2 hmpD).1
    have hsz64 : (mpSize.setWidth 64).toNat = limbs.length := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := mpSize.isLt; omega), hsz]
    unfold LkHeapObj.atPtr at hm
    rw [hpay] at hm
    unfold LkObjPayload.atPtr at hm
    simp only [hmpD, ↓reduceIte] at hm
    sym =>
      fsteps
      ftactic =>
        refine wp_call_spec hFromLimbs ?_
        dsimp only [vals, Arg.val]
        refine ⟨st, limbs,
          LeanObjHdr.bytesRep.atPtr o e.hdr ⋆
          cell (t := i32) (o + 8#64) mpAlloc ⋆
          cell (t := i32) (o + 12#64) mpSize ⋆
          cell64 (o + 16#64) mpD ⋆
          region (o + 24#64) (e.cap - 24) ⋆
          region (mpD + BitVec.ofNat 64 (limbs.length * 8)) (limbCap - limbs.length * 8) ⋆ R,
          hwfSt, by rw [hsz64]; exact Nat.le_refl _, by rw [hsz64]; exact hlenMax,
          by rwa [hsz64, List.take_length], by rwa [hsz64, List.take_length],
          by framecalc using hm, ?_⟩
        intro res st' m' hwf' hExt hlen' hne' hden' hm'
        dsimp only [wp]
        rw [hsz64, List.take_length] at hlen' hden'
        refine hQ res st' m' hwf' hExt hlen' hne' hden' ?_
        unfold LkHeapObj.atPtr
        rw [hpay]
        unfold LkObjPayload.atPtr
        simp only [hmpD, ↓reduceIte]
        framecalc using hm'

theorem lk_ln_to_nat_wp (Γ : Env)
    (hLen : Γ.Has "bi_limb_len" biLimbLenSpec)
    (hToU64 : Γ.Has "ln_to_u64_sat" lnToU64SatSpec)
    (hToLimbs : Γ.Has "ln_to_le_limbs" lnToLeLimbsSpec)
    (hAllocU64 : Γ.Has "lk_alloc_mpz_u64" lkAllocMpzU64Spec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkLnToNatSpec xs m Q X → Func.wp Γ lk_ln_to_nat.body xs m Q X := by
  rintro ⟨rt, pool, h, ⟨⟩⟩ m Q X ⟨regs, live, rm, st, nVal, R, hwf, hden, hm, hQ⟩
  have hhNe : h ≠ 0#64 := lnDenotes_ne_zero hden
  have hnlMax : lnLimbs nVal < biMaxLimbs := lnDenotes_limbs_lt_max hden
  have hnlToNat : (BitVec.ofNat 64 (lnLimbs nVal)).toNat = lnLimbs nVal := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold biMaxLimbs at hnlMax; omega)]
  dsimp only [Func.wp, lk_ln_to_nat, lk_ln_to_nat_body]
  sym =>
    fsteps
    ftactic =>
      refine wp_call_spec hLen ?_
      dsimp only [vals, Arg.val]
      refine ⟨st, (nVal : Int), MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R,
        hwf, hden, by framecalc using hm, ?_⟩
      dsimp only
      rw [← lnLimbs_eq_biLimbs nVal]
      sym =>
        fsteps
        · ftactic =>
            have hnl0 : lnLimbs nVal = 0 := by
              have h0 : BitVec.ofNat 64 (lnLimbs nVal) = 0#64 := by assumption
              have := congrArg BitVec.toNat h0; rw [hnlToNat] at this; exact this
            have hn0 : nVal = 0 := by
              by_cases hne : nVal = 0
              · exact hne
              · have := lnLimbs_pos_of_ne_zero hne; omega
            unfold LkNatOut
            simp only [hn0, show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; omega, ↓reduceIte]
            exact ⟨by decide, sep_cast hm (by ac_rfl)⟩
        · ftactic =>
            have hnl1 : lnLimbs nVal = 1 := by
              have h1 : BitVec.ofNat 64 (lnLimbs nVal) = 1#64 := by assumption
              have := congrArg BitVec.toNat h1; rw [hnlToNat] at this; exact this
            have hn64 : nVal < 2 ^ 64 := lnLimbs_le_one_iff.mp (by omega)
            have hnPos : 0 < nVal := by
              by_cases hz : nVal = 0
              · subst hz; simp [lnLimbs, limbLenNat] at hnl1
              · omega
            refine wp_call_spec hToU64 ?_
            dsimp only [vals, Arg.val]
            refine ⟨st, nVal, MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R,
              hwf, hden, by framecalc using hm, ?_⟩
            dsimp only
            have hsat : lnToU64Sat nVal = BitVec.ofNat 64 nVal := by
              unfold lnToU64Sat; simp [hn64]
            rw [hsat]
            have hvToNat : (BitVec.ofNat 64 nVal).toNat = nVal := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
            sym =>
              fsteps
              · ftactic =>
                  have hle : nVal ≤ lkMaxSmallNat := by
                    have : (BitVec.ofNat 64 nVal).toNat ≤ lkMaxSmallNat := by
                      unfold lkMaxSmallNat; c0_grind
                    omega
                  unfold LkNatOut
                  simp only [hle, ↓reduceIte]
                  exact ⟨by
                    change (BitVec.ofNat 64 nVal <<< (1 : BitVec 64)) ||| (1 : BitVec 64) = _
                    exact bv64_shl1_or1_eq_lkBox _, sep_cast hm (by ac_rfl)⟩
              · ftactic =>
                  have hgt : ¬ nVal ≤ lkMaxSmallNat := by
                    have : lkMaxSmallNat < (BitVec.ofNat 64 nVal).toNat := by
                      unfold lkMaxSmallNat; c0_grind
                    omega
                  refine wp_call_spec hAllocU64 ?_
                  dsimp only [vals, Arg.val]
                  refine ⟨regs, live, rm, BiPool.At pool st ⋆ R, by framecalc using hm, ?_⟩
                  rintro p m1 (⟨rfl, regs', hgeom', hm1⟩ |
                    ⟨regs', lp, lcap, zcap, hgeom', hpNe, hpSc, hpMod, hlpNe, hlpNeP, hlpMod,
                      h8le, h24le, hlpNone, hpNone, hm1⟩)
                  · dsimp only [wp]
                    refine hQ 0#64 m1 ?_
                    unfold LkNatOut
                    simp only [hgt, ↓reduceIte]
                    exact Or.inl ⟨trivial, regs', hgeom', hm1⟩
                  · dsimp only [wp]
                    refine hQ p m1 ?_
                    unfold LkNatOut
                    simp only [hgt, ↓reduceIte]
                    refine Or.inr ⟨regs', lp, [BitVec.ofNat 64 nVal], lcap, zcap,
                      hgeom', hpNe, hpSc, hpMod, hlpNe, hlpNeP, hlpMod,
                      by simp [hnl1], by simp, ?_, by rw [limbsVal_singleton, hvToNat],
                      by simpa using h8le, h24le, hlpNone, hpNone, by simpa using hm1⟩
                    intro hz
                    have hz' : BitVec.ofNat 64 nVal = 0#64 := by simpa using hz
                    have := congrArg BitVec.toNat hz'
                    rw [hvToNat] at this
                    change nVal = 0 at this; omega
        · ftactic =>
            exfalso
            unfold biMaxLimbs at hnlMax
            have : (0x0FFFFFFF : Nat) < (BitVec.ofNat 64 (lnLimbs nVal)).toNat := by c0_grind
            omega
        · ftactic =>
            have hnlGe2 : 2 ≤ lnLimbs nVal := by
              have hne0 : BitVec.ofNat 64 (lnLimbs nVal) ≠ 0#64 := by assumption
              have hne1 : BitVec.ofNat 64 (lnLimbs nVal) ≠ 1#64 := by assumption
              have h0 : lnLimbs nVal ≠ 0 := fun hz => hne0 (by simp [hz])
              have h1 : lnLimbs nVal ≠ 1 := fun h => hne1 (by simp [h])
              omega
            have hgt : ¬ nVal ≤ lkMaxSmallNat := by
              intro hle
              have hlt64 : nVal < 2 ^ 64 := by unfold lkMaxSmallNat at hle; omega
              have := lnLimbs_le_one_iff.mpr hlt64
              omega
            have hshl :
                (BitVec.ofNat 64 (lnLimbs nVal) <<< (3 : BitVec 64)).toNat = lnLimbs nVal * 8 := by
              rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
                show ((3 : BitVec 64)).toNat = 3 from rfl, hnlToNat, Nat.shiftLeft_eq,
                show (2 : Nat) ^ 3 = 8 from rfl,
                Nat.mod_eq_of_lt (by unfold biMaxLimbs at hnlMax; omega)]
            refine wp_call_spec hMalloc ?_
            dsimp only [vals, Arg.val]
            refine ⟨regs, live, lkRtMetaMem rt rm ⋆ BiPool.At pool st ⋆ R,
              by framecalc using hm, ?_⟩
            rintro lp m1 (⟨rfl, _, hm1⟩ |
              ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlpFit, hlpNone, hm1⟩)
            · sym =>
                fsteps
                ftactic =>
                  unfold LkNatOut; simp only [hgt, ↓reduceIte]
                  exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, sep_cast hm1 (by ac_rfl)⟩
            · change (BitVec.ofNat 64 (lnLimbs nVal) <<< (3 : BitVec 64)).toNat ≤ lcap at hlcapGe
              rw [hshl] at hlcapGe
              sym =>
                fsteps
                ftactic =>
                  refine wp_call_spec hMalloc ?_
                  dsimp only [vals, Arg.val]
                  refine ⟨regs1, AllocMap.insert live lp lcap,
                    region lp lcap ⋆ lkRtMetaMem rt rm ⋆ BiPool.At pool st ⋆ R,
                    by framecalc using hm1, ?_⟩
                  rintro zp m2 (⟨rfl, _, hm2⟩ |
                    ⟨regs2, zcap, hgeom2, hzpNe, hzpMod, h24le, _, _, _, hzpFit, hzpNone, hm2⟩)
                  · sym =>
                      fsteps
                      ftactic =>
                        refine wp_call_spec hFree ?_
                        dsimp only [vals, Arg.val]
                        refine ⟨regs1, AllocMap.insert live lp lcap,
                          lkRtMetaMem rt rm ⋆ BiPool.At pool st ⋆ R, ?_⟩
                        simp only [hlpNe, ↓reduceIte]
                        refine ⟨lcap, AllocMap.insert_self live lp lcap,
                          by framecalc using hm2, ?_⟩
                        intro regs2 m3 hgeom2 hm3
                        dsimp only [wp]
                        rw [AllocMap.erase_insert_of_none hlpNone] at hm3
                        refine hQ 0#64 m3 ?_
                        unfold LkNatOut; simp only [hgt, ↓reduceIte]
                        exact Or.inl ⟨trivial, regs2, sameRegionsGeom_trans hgeom1 hgeom2,
                          sep_cast hm3 (by ac_rfl)⟩
                  · have hlpNeZp : lp ≠ zp := fun heq => by
                      subst heq; rw [AllocMap.insert_self] at hzpNone; nomatch hzpNone
                    have hzpNoneLive : live zp = none := by
                      rwa [AllocMap.insert_ne live (Ne.symm hlpNeZp)] at hzpNone
                    have hzpSc : isTaggedScalar zp = false := isTaggedScalar_of_mod16 hzpMod
                    obtain ⟨dstXs, hdstLen, hm2a⟩ :=
                      region_split_array64 (p := lp) (n := lnLimbs nVal) (cap := lcap)
                        (R := MultiHeapInv rt regs2
                            (AllocMap.insert (AllocMap.insert live lp lcap) zp zcap) ⋆
                          region zp zcap ⋆ lkRtMetaMem rt rm ⋆ BiPool.At pool st ⋆ R)
                        hlcapGe (by omega) (sep_cast hm2 (by ac_rfl))
                    clear hm2
                    sym =>
                      fsteps
                      ftactic =>
                        refine wp_call_spec hToLimbs ?_
                        dsimp only [vals, Arg.val]
                        refine ⟨st, nVal, dstXs,
                          MultiHeapInv rt regs2
                            (AllocMap.insert (AllocMap.insert live lp lcap) zp zcap) ⋆
                          region zp zcap ⋆
                          region (lp + BitVec.ofNat 64 (lnLimbs nVal * 8))
                            (lcap - lnLimbs nVal * 8) ⋆
                          lkRtMetaMem rt rm ⋆ R,
                          hwf, hden, by rw [hnlToNat, hdstLen]; exact Nat.le_refl _,
                          by framecalc using hm2a, ?_, fun hlt => absurd hlt (by omega)⟩
                        intro _ dstXs' m3 hlen' hval' htop' hm3
                        have hdstLen' : dstXs'.length = lnLimbs nVal := hlen'.trans hdstLen
                        rw [← hdstLen', List.take_length] at hval'
                        obtain ⟨zw0, zw1, zw2, zw3, hm3a⟩ :=
                          region_split_mpz_hdr (p := zp) (cap := zcap)
                            (R := BiPool.At pool st ⋆ array64 lp dstXs' ⋆
                              MultiHeapInv rt regs2
                                (AllocMap.insert (AllocMap.insert live lp lcap) zp zcap) ⋆
                              region (lp + BitVec.ofNat 64 (lnLimbs nVal * 8))
                                (lcap - lnLimbs nVal * 8) ⋆
                              lkRtMetaMem rt rm ⋆ R)
                            h24le (by omega) (sep_cast hm3 (by ac_rfl))
                        clear hm3
                        unfold lkRtMetaMem at hm3a
                        sym =>
                          fsteps
                          ftactic =>
                            rename_i m4 hm4
                            unfold LkNatOut; simp only [hgt, ↓reduceIte]
                            refine Or.inr ⟨regs2, lp, dstXs', lcap, zcap,
                              sameRegionsGeom_trans hgeom1 hgeom2,
                              hzpNe, hzpSc, hzpMod, hlpNe, hlpNeZp, hlpMod,
                              hdstLen', by omega, by rw [hdstLen']; exact htop' (by omega), hval',
                              by rw [hdstLen']; exact hlcapGe, h24le, hlpNone, hzpNoneLive, ?_⟩
                            unfold lkRtMetaMem LkHeapObj.atPtr LkObjPayload.atPtr
                            rw [LeanObjHdr.bytesRep_atPtr_eq_cell64, lkMkMpzHdr_toWord]
                            simp only [hlpNe, ↓reduceIte, BitVec.ofNat_toNat, hdstLen']
                            framecalc using hm4

/-! ## 6. Comparison & Arithmetic WP Proofs (`beq`, `ble`, `succ`, `add`) -/

theorem lk_nat_beq_wp (Γ : Env) :
    ∀ xs m Q X, lkNatBeqSpec xs m Q X → Func.wp Γ lk_nat_beq.body xs m Q X := by
  rintro ⟨_pool, a, b, ⟨⟩⟩ m Q X ⟨aVal, bVal, R, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_beq, lk_nat_beq_body]
  by_cases hab : a = b
  · subst hab
    have hveq : aVal = bVal := by
      rcases sep_or_l.mp hm with hA | hD
      · rw [sep_pure_l, sep_pure_l] at hA; exact hA.2.1
      · exact lkNatMem_disjoint_eq_val (R := R) (sep_cast hD (by ac_rfl))
    sym => fsteps; tactic => simpa [hveq] using hQ
  · have hDisj : (LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R) m := by
      rcases sep_or_l.mp hm with hA | hD
      · rw [sep_pure_l] at hA; exact absurd hA.1 hab
      · exact sep_cast hD (by ac_rfl)
    by_cases ha : aVal ≤ lkMaxSmallNat
    · obtain ⟨haEq, haSc, _, _⟩ :=
        lkNatMem_scalar_props (o := a) (R := LkNatMem b bVal ⋆ R) ha (sep_cast hDisj (by ac_rfl))
      have haOdd : (a &&& 1#64) ≠ 0#64 := bne_iff_ne.mp haSc
      have hne : aVal ≠ bVal := by
        intro heq; subst heq
        obtain ⟨hbEq, _, _, _⟩ :=
          lkNatMem_scalar_props (o := b) (R := LkNatMem a aVal ⋆ R) ha (sep_cast hDisj (by ac_rfl))
        exact hab (haEq.trans hbEq.symm)
      sym => fsteps; tactic => simpa [hne] using hQ
    · obtain ⟨eA, maA, msA, mdA, lsA, lcA, haSc, hpayA, hwfA, hmdA, hlenMaxA, _, hposA, htopA,
        hvalA, hmA⟩ := lkNatMem_mpz_props (o := a) (n := aVal) (R := LkNatMem b bVal ⋆ R)
          (by omega) (sep_cast hDisj (by ac_rfl))
      have haEv : (a &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar haSc
      by_cases hb : bVal ≤ lkMaxSmallNat
      · obtain ⟨_, hbSc, _, _⟩ :=
          lkNatMem_scalar_props (o := b) (R := eA.atPtr a ⋆ R) hb (sep_cast hmA (by ac_rfl))
        have hbOdd : (b &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hbSc
        have hne : aVal ≠ bVal := by omega
        sym => fsteps; tactic => simpa [hne] using hQ
      · obtain ⟨eB, maB, msB, mdB, lsB, lcB, hbSc, hpayB, hwfB, hmdB, hlenMaxB, _, hposB, htopB,
          hvalB, hmAB⟩ := lkNatMem_mpz_props (o := b) (n := bVal) (R := eA.atPtr a ⋆ R)
            (by omega) (sep_cast hmA (by ac_rfl))
        have hbEv : (b &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar hbSc
        have hszA : msA.toNat = lsA.length := by rw [hpayA] at hwfA; exact (hwfA.2.2.2.2 hmdA).1
        have hszB : msB.toNat = lsB.length := by rw [hpayB] at hwfB; exact (hwfB.2.2.2.2 hmdB).1
        have hszA64 : (msA.setWidth 64).toNat = lsA.length := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msA.isLt; omega), hszA]
        have hszB64 : (msB.setWidth 64).toNat = lsB.length := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msB.isLt; omega), hszB]
        have hmAB_raw := hmAB
        unfold LkHeapObj.atPtr at hmAB; rw [hpayA, hpayB] at hmAB
        unfold LkObjPayload.atPtr at hmAB; simp only [hmdA, hmdB, ↓reduceIte] at hmAB
        by_cases hlenEq : lsA.length = lsB.length
        · have hmsEq : msA.setWidth 64 = msB.setWidth 64 :=
            BitVec.eq_of_toNat_eq (by rw [hszA64, hszB64, hlenEq])
          have hfitA : lsA.length * 8 < 2 ^ 64 := by unfold biMaxLimbs at hlenMaxA; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_while_record (ts := [i64]) (α := BitVec 64)
                (fun i => (i, ())) (fun i => lsA.length - i.toNat)
                (fun i => ∃ (hi : i.toNat ≤ lsA.length),
                  ∀ j (hj : j < i.toNat), lsA[j]'(by omega) = lsB[j]'(by omega))
                (fun _ => emp) (fun m' => m' = m)
                (fun _L hL => by
                  dsimp only [wp, vals, Arg.val]
                  exact hL 0#64 m ⟨Nat.zero_le _, fun _ h => by simp at h⟩ (by rw [emp_sep]))
                fun _L i m1 ⟨hi_le, hall⟩ hm1 ih => ?_
              rw [emp_sep] at hm1; subst m1; dsimp only [Blocks.get]
              by_cases hilt : i.toNat < lsA.length
              · have hult : i.ult (msA.setWidth 64) = true := by
                  unfold BitVec.ult; rw [hszA64]; simp [hilt]
                have hi_mulA : mdA + i * 8#64 = mdA + BitVec.ofNat 64 (8 * i.toNat) := by
                  congr 1; apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                    Nat.mul_comm]
                have hi_mulB : mdB + i * 8#64 = mdB + BitVec.ofNat 64 (8 * i.toNat) := by
                  congr 1; apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                    Nat.mul_comm]
                have hldA : loadVal m i64 (mdA + i * 8#64) = some lsA[i.toNat] := by
                  rw [hi_mulA]
                  exact loadVal_mpz_limbs (p := a) (F := eB.atPtr b ⋆ R) hpayA hmdA
                    (sep_cast hmAB_raw (by ac_rfl)) hilt
                have hldB : loadVal m i64 (mdB + i * 8#64) = some (lsB[i.toNat]'(by omega)) := by
                  rw [hi_mulB]
                  exact loadVal_mpz_limbs (p := b) (F := eA.atPtr a ⋆ R) hpayB hmdB
                    (sep_cast hmAB_raw (by ac_rfl)) (by omega)
                refine FC.Head.head_wp_cmp_ult rfl rfl
                  ⟨fun _ => FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl
                    ⟨lsA[i.toNat], hldA, FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl
                      ⟨lsB[i.toNat]'(by omega), hldB, ?_⟩)⟩),
                   fun hf => absurd (hult.symm.trans hf) (by decide)⟩
                by_cases hli : lsA[i.toNat] = lsB[i.toNat]'(by omega)
                · have hne_b : (lsA[i.toNat] != lsB[i.toNat]'(by omega)) = false := by simp [hli]
                  have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  refine FC.Head.head_wp_cmp_ne rfl rfl
                    ⟨fun ht => absurd (ht.symm.trans hne_b) (by decide),
                     fun _ => FC.Head.head_wp_add rfl rfl (ih (i + 1#64) m (by rw [hi1]; omega)
                       ⟨by rw [hi1]; omega, fun j hj => by
                         rw [hi1] at hj
                         by_cases hji : j = i.toNat
                         · subst hji; exact hli
                         · exact hall j (by omega)⟩ (by rw [emp_sep]))⟩
                · have hne_b : (lsA[i.toNat] != lsB[i.toNat]'(by omega)) = true := by simp [hli]
                  have hvalNe : aVal ≠ bVal := fun hv => by
                    have hlsEq := limbsVal_inj_of_len_eq hlenEq (hvalA.trans (hv.trans hvalB.symm))
                    exact hli (by subst hlsEq; rfl)
                  refine FC.Head.head_wp_cmp_ne rfl rfl
                    ⟨fun _ => by dsimp only [wp, vals, Arg.val]; simpa [hvalNe] using hQ,
                     fun hf => absurd (hne_b.symm.trans hf) (by decide)⟩
              · have hult : i.ult (msA.setWidth 64) = false := by
                  unfold BitVec.ult; rw [hszA64]; simp [hilt]
                have hlsEq : lsA = lsB := List.ext_getElem hlenEq fun j hj1 _ => hall j (by omega)
                have hvalEq : aVal = bVal := by rw [← hvalA, ← hvalB, hlsEq]
                exact FC.Head.head_wp_cmp_ult rfl rfl
                  ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                   fun _ => by dsimp only [wp, vals, Arg.val]; simpa [hvalEq] using hQ⟩
        · have hmsNe : msA.setWidth 64 ≠ msB.setWidth 64 := fun heq => by
            have := congrArg BitVec.toNat heq; rw [hszA64, hszB64] at this; exact hlenEq this
          have hvalNe : aVal ≠ bVal := by
            intro hv
            by_cases hlt : lsA.length < lsB.length
            · have := limbsVal_lt_of_len_lt hlt htopB; omega
            · have := limbsVal_lt_of_len_lt (by omega : lsB.length < lsA.length) htopA; omega
          sym => fsteps; tactic => simpa [hvalNe] using hQ

theorem lk_nat_ble_wp (Γ : Env) :
    ∀ xs m Q X, lkNatBleSpec xs m Q X → Func.wp Γ lk_nat_ble.body xs m Q X := by
  rintro ⟨_pool, a, b, ⟨⟩⟩ m Q X ⟨aVal, bVal, R, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_ble, lk_nat_ble_body]
  by_cases hab : a = b
  · subst hab
    have hveq : aVal = bVal := by
      rcases sep_or_l.mp hm with hA | hD
      · rw [sep_pure_l, sep_pure_l] at hA; exact hA.2.1
      · exact lkNatMem_disjoint_eq_val (R := R) (sep_cast hD (by ac_rfl))
    sym => fsteps; tactic => simpa [hveq] using hQ
  · have hDisj : (LkNatMem a aVal ⋆ LkNatMem b bVal ⋆ R) m := by
      rcases sep_or_l.mp hm with hA | hD
      · rw [sep_pure_l] at hA; exact absurd hA.1 hab
      · exact sep_cast hD (by ac_rfl)
    by_cases ha : aVal ≤ lkMaxSmallNat
    · obtain ⟨_, haSc, haUnbox, _⟩ :=
        lkNatMem_scalar_props (o := a) (R := LkNatMem b bVal ⋆ R) ha (sep_cast hDisj (by ac_rfl))
      have haOdd : (a &&& 1#64) ≠ 0#64 := bne_iff_ne.mp haSc
      by_cases hb : bVal ≤ lkMaxSmallNat
      · obtain ⟨_, hbSc, hbUnbox, _⟩ :=
          lkNatMem_scalar_props (o := b) (R := LkNatMem a aVal ⋆ R) hb (sep_cast hDisj (by ac_rfl))
        have hbOdd : (b &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hbSc
        have hshA : (a >>> 1#64).toNat = aVal := by
          simpa [lkUnbox, BitVec.ushiftRight_eq'] using haUnbox
        have hshB : (b >>> 1#64).toNat = bVal := by
          simpa [lkUnbox, BitVec.ushiftRight_eq'] using hbUnbox
        sym =>
          fsteps
          · ftactic =>
              have hle : aVal ≤ bVal := by
                have : (a >>> 1#64).toNat ≤ (b >>> 1#64).toNat := by c0_grind
                omega
              simpa [hle] using hQ
          · ftactic =>
              have hgt : ¬ aVal ≤ bVal := by
                have : (b >>> 1#64).toNat < (a >>> 1#64).toNat := by c0_grind
                omega
              simpa [hgt] using hQ
      · obtain ⟨_, _, _, _, _, _, hbSc, _⟩ :=
          lkNatMem_mpz_props (o := b) (n := bVal) (R := LkNatMem a aVal ⋆ R)
            (by omega) (sep_cast hDisj (by ac_rfl))
        have hbEv : (b &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar hbSc
        have hle : aVal ≤ bVal := by omega
        sym => fsteps; tactic => simpa [hle] using hQ
    · obtain ⟨eA, maA, msA, mdA, lsA, lcA, haSc, hpayA, hwfA, hmdA, hlenMaxA, _, hposA, htopA,
        hvalA, hmA⟩ := lkNatMem_mpz_props (o := a) (n := aVal) (R := LkNatMem b bVal ⋆ R)
          (by omega) (sep_cast hDisj (by ac_rfl))
      have haEv : (a &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar haSc
      by_cases hb : bVal ≤ lkMaxSmallNat
      · obtain ⟨_, hbSc, _, _⟩ :=
          lkNatMem_scalar_props (o := b) (R := eA.atPtr a ⋆ R) hb (sep_cast hmA (by ac_rfl))
        have hbOdd : (b &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hbSc
        have hgt : ¬ aVal ≤ bVal := by omega
        sym => fsteps; tactic => simpa [hgt] using hQ
      · obtain ⟨eB, maB, msB, mdB, lsB, lcB, hbSc, hpayB, hwfB, hmdB, hlenMaxB, _, hposB, htopB,
          hvalB, hmAB⟩ := lkNatMem_mpz_props (o := b) (n := bVal) (R := eA.atPtr a ⋆ R)
            (by omega) (sep_cast hmA (by ac_rfl))
        have hbEv : (b &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar hbSc
        have hszA : msA.toNat = lsA.length := by rw [hpayA] at hwfA; exact (hwfA.2.2.2.2 hmdA).1
        have hszB : msB.toNat = lsB.length := by rw [hpayB] at hwfB; exact (hwfB.2.2.2.2 hmdB).1
        have hszA64 : (msA.setWidth 64).toNat = lsA.length := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msA.isLt; omega), hszA]
        have hszB64 : (msB.setWidth 64).toNat = lsB.length := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msB.isLt; omega), hszB]
        have hmAB_raw := hmAB
        unfold LkHeapObj.atPtr at hmAB; rw [hpayA, hpayB] at hmAB
        unfold LkObjPayload.atPtr at hmAB; simp only [hmdA, hmdB, ↓reduceIte] at hmAB
        by_cases hlenEq : lsA.length = lsB.length
        · have hmsEq : msA.setWidth 64 = msB.setWidth 64 :=
            BitVec.eq_of_toNat_eq (by rw [hszA64, hszB64, hlenEq])
          have hfitA : lsA.length * 8 < 2 ^ 64 := by unfold biMaxLimbs at hlenMaxA; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_join_group (fun _ m' => m' = m)
                (fun _ _ m0 hm0 => ?_)
                (fun J hJ => FC.Head.head_wp_cmp_ne rfl rfl
                  ⟨fun ht => by simp [haEv] at ht,
                   fun _ => by dsimp only [wp, vals, Arg.val]; exact hJ () m rfl⟩)
              subst m0
              dsimp only [Blocks.get]
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_while_record (ts := [i64]) (α := BitVec 64)
                    (fun i => (i, ())) (fun i => i.toNat)
                    (fun i => i.toNat ≤ lsA.length ∧
                      ∀ j, i.toNat ≤ j → (hj : j < lsA.length) →
                        lsA[j]'(by omega) = lsB[j]'(by omega))
                    (fun _ => emp) (fun m' => m' = m)
                    (fun _L hL => by
                      dsimp only [wp, vals, Arg.val]
                      exact hL (msA.setWidth 64) m ⟨by rw [hszA64]; exact Nat.le_refl _,
                        fun j hj1 hj2 => by rw [hszA64] at hj1; omega⟩ (by rw [emp_sep]))
                    fun _L i m1 ⟨hi_le, hall⟩ hm1 ih => ?_
                  rw [emp_sep] at hm1; subst m1; dsimp only [Blocks.get]
                  by_cases hipos : 0 < i.toNat
                  · have hugt : (0#64 : BitVec 64).ult i = true := by
                      unfold BitVec.ult; simp [hipos]
                    have hi1 : (i - 1#64).toNat = i.toNat - 1 := by
                      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
                        show (1#64 : BitVec 64).toNat = 1 from rfl]
                    have hi1_lt : (i - 1#64).toNat < lsA.length := by omega
                    have hi_mulA : mdA + (i - 1#64) * 8#64 =
                        mdA + BitVec.ofNat 64 (8 * (i - 1#64).toNat) := by
                      congr 1; apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                        Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
                    have hi_mulB : mdB + (i - 1#64) * 8#64 =
                        mdB + BitVec.ofNat 64 (8 * (i - 1#64).toNat) := by
                      congr 1; apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                        Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
                    let la := lsA[(i - 1#64).toNat]'hi1_lt
                    let lb := lsB[(i - 1#64).toNat]'(by omega)
                    have hldA : loadVal m i64 (mdA + (i - 1#64) * 8#64) = some la := by
                      rw [hi_mulA]
                      exact loadVal_mpz_limbs (p := a) (F := eB.atPtr b ⋆ R) hpayA hmdA
                        (sep_cast hmAB_raw (by ac_rfl)) hi1_lt
                    have hldB : loadVal m i64 (mdB + (i - 1#64) * 8#64) = some lb := by
                      rw [hi_mulB]
                      exact loadVal_mpz_limbs (p := b) (F := eA.atPtr a ⋆ R) hpayB hmdB
                        (sep_cast hmAB_raw (by ac_rfl)) (by omega)
                    refine FC.Head.head_wp_cmp_ugt rfl rfl
                      ⟨fun _ => FC.Head.head_wp_sub rfl rfl
                        (FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl
                          ⟨la, hldA,
                           FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl
                            ⟨lb, hldB, ?_⟩)⟩)),
                       fun hf => absurd (hugt.symm.trans hf) (by decide)⟩
                    by_cases hli : la = lb
                    · have hne_b : (la != lb) = false := by simp [hli]
                      refine FC.Head.head_wp_cmp_ne rfl rfl
                        ⟨fun ht => absurd (ht.symm.trans hne_b) (by decide),
                         fun _ => ih (i - 1#64) m (by rw [hi1]; omega)
                           ⟨by omega, fun j hj1 hj2 => by
                             by_cases hji : j = (i - 1#64).toNat
                             · subst hji; exact hli
                             · exact hall j (by omega) hj2⟩ (by rw [emp_sep])⟩
                    · have hne_b : (la != lb) = true := by simp [hli]
                      refine FC.Head.head_wp_cmp_ne rfl rfl
                        ⟨fun _ => ?_, fun hf => absurd (hne_b.symm.trans hf) (by decide)⟩
                      by_cases hlt_l : la.toNat < lb.toNat
                      · have hult_l : la.ult lb = true := by unfold BitVec.ult; simp [hlt_l]
                        have hvalLt : aVal < bVal := by
                          rw [← hvalA, ← hvalB]
                          exact limbsVal_lt_of_hi_eq hlenEq hi1_lt hlt_l
                            (fun j hj1 hj2 => hall j (by omega) hj2)
                        sym => fsteps; tactic => simpa [show aVal ≤ bVal by omega] using hQ
                      · have hult_l : la.ult lb = false := by unfold BitVec.ult; simp [hlt_l]
                        have hgt_l : lb.toNat < la.toNat := by
                          have hne_tn : la.toNat ≠ lb.toNat :=
                            fun h => hli (BitVec.eq_of_toNat_eq h)
                          omega
                        have hvalGt : bVal < aVal := by
                          rw [← hvalA, ← hvalB]
                          exact limbsVal_lt_of_hi_eq hlenEq.symm (by omega) hgt_l
                            (fun j hj1 hj2 => (hall j (by omega) (by omega)).symm)
                        sym => fsteps; tactic => simpa [show ¬ aVal ≤ bVal by omega] using hQ
                  · have hugt : (0#64 : BitVec 64).ult i = false := by
                      unfold BitVec.ult; simp [hipos]
                    have hlsEq : lsA = lsB :=
                      List.ext_getElem hlenEq fun j hj1 _ => hall j (by omega) hj1
                    have hvalEq : aVal = bVal := by rw [← hvalA, ← hvalB, hlsEq]
                    exact FC.Head.head_wp_cmp_ugt rfl rfl
                      ⟨fun ht => absurd (ht.symm.trans hugt) (by decide),
                       fun _ => by dsimp only [wp, vals, Arg.val]; simpa [hvalEq] using hQ⟩
        · have hmsNe : msA.setWidth 64 ≠ msB.setWidth 64 := fun heq => by
            have := congrArg BitVec.toNat heq; rw [hszA64, hszB64] at this; exact hlenEq this
          by_cases hlt : lsA.length < lsB.length
          · have hult : (msA.setWidth 64).ult (msB.setWidth 64) = true := by
              unfold BitVec.ult; rw [hszA64, hszB64]; simp [hlt]
            have hvalLt : aVal < bVal := by
              rw [← hvalA, ← hvalB]; exact limbsVal_lt_of_len_lt hlt htopB
            sym => fsteps; tactic => simpa [show aVal ≤ bVal by omega] using hQ
          · have hult : (msA.setWidth 64).ult (msB.setWidth 64) = false := by
              unfold BitVec.ult; rw [hszA64, hszB64]; simp [hlt]
            have hvalGt : bVal < aVal := by
              rw [← hvalA, ← hvalB]
              exact limbsVal_lt_of_len_lt (by omega : lsB.length < lsA.length) htopA
            sym => fsteps; tactic => simpa [show ¬ aVal ≤ bVal by omega] using hQ

theorem lk_nat_succ_wp (Γ : Env)
    (hAllocU64 : Γ.Has "lk_alloc_mpz_u64" lkAllocMpzU64Spec)
    (hToLn : Γ.Has "lk_nat_to_ln" lkNatToLnSpec)
    (hLnAdd : Γ.Has "ln_add" lnAddSpec)
    (hLnToNat : Γ.Has "lk_ln_to_nat" lkLnToNatSpec) :
    ∀ xs m Q X, lkNatSuccSpec xs m Q X → Func.wp Γ lk_nat_succ.body xs m Q X := by
  rintro ⟨rt, pool, a, ⟨⟩⟩ m Q X ⟨regs, live, rm, st, aVal, R, hwf, hlim, hfree, hscr, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_succ, lk_nat_succ_body]
  by_cases ha : aVal ≤ lkMaxSmallNat
  · obtain ⟨_, haSc, haUnbox, _⟩ :=
      lkNatMem_scalar_props (o := a)
        (R := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ BiPool.At pool st ⋆ R) ha
        (sep_cast hm (by ac_rfl))
    have haOdd : (a &&& 1#64) ≠ 0#64 := bne_iff_ne.mp haSc
    have hshA : (a >>> 1#64).toNat = aVal := by
      simpa [lkUnbox, BitVec.ushiftRight_eq'] using haUnbox
    sym =>
      fsteps
      · ftactic =>
          have hlt : aVal < lkMaxSmallNat := by
            have : (a >>> 1#64).toNat < lkMaxSmallNat := by unfold lkMaxSmallNat; c0_grind
            omega
          have hadd : (a >>> 1#64) + 1#64 = BitVec.ofNat 64 (aVal + 1) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, hshA, show (1#64 : BitVec 64).toNat = 1 from rfl,
              BitVec.toNat_ofNat]
          refine hQ _ st m hwf (PoolState.Extends.refl st) ?_
          unfold LkNatOut
          simp only [show aVal + 1 ≤ lkMaxSmallNat by omega, ↓reduceIte]
          exact ⟨by simp only [lkBox]; rw [← hadd]; rfl, sep_cast hm (by ac_rfl)⟩
      · ftactic =>
          have heqMax : aVal = lkMaxSmallNat := by
            have : lkMaxSmallNat ≤ (a >>> 1#64).toNat := by unfold lkMaxSmallNat; c0_grind
            omega
          have hsuccEq : aVal + 1 = 2 ^ 63 := by rw [heqMax]; unfold lkMaxSmallNat; omega
          have hnotSmall : ¬ aVal + 1 ≤ lkMaxSmallNat := by unfold lkMaxSmallNat; omega
          have hnl1 : lnLimbs (aVal + 1) = 1 := by
            have hle1 : lnLimbs (aVal + 1) ≤ 1 := lnLimbs_le_one_iff.mpr (by omega)
            have hpos1 : 0 < lnLimbs (aVal + 1) := lnLimbs_pos_of_ne_zero (by omega)
            omega
          refine wp_call_spec hAllocU64 ?_
          dsimp only [vals, Arg.val]
          refine ⟨regs, live, rm, BiPool.At pool st ⋆ LkNatMem a aVal ⋆ R,
            by framecalc using hm, ?_⟩
          rintro p m1 (⟨rfl, regs', hgeom', hm1⟩ |
            ⟨regs', lp, lcap, zcap, hgeom', hpNe, hpSc, hpMod, hlpNe, hlpNeP, hlpMod,
              h8le, h24le, hlpNone, hpNone, hm1⟩)
          · dsimp only [wp]
            refine hQ 0#64 st m1 hwf (PoolState.Extends.refl st) ?_
            unfold LkNatOut; simp only [hnotSmall, ↓reduceIte]
            exact Or.inl ⟨trivial, regs', hgeom', hm1⟩
          · dsimp only [wp]
            refine hQ p st m1 hwf (PoolState.Extends.refl st) ?_
            unfold LkNatOut; simp only [hnotSmall, ↓reduceIte]
            exact Or.inr ⟨regs', lp, [0x8000000000000000#64], lcap, zcap,
              hgeom', hpNe, hpSc, hpMod, hlpNe, hlpNeP, hlpMod,
              by simp [hnl1], by decide, by decide,
              by rw [limbsVal_singleton, hsuccEq]; rfl,
              by simpa using h8le, h24le, hlpNone, hpNone, by simpa using hm1⟩
  · obtain ⟨_, _, _, _, _, _, haSc, _⟩ :=
      lkNatMem_mpz_props (o := a) (n := aVal)
        (R := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ BiPool.At pool st ⋆ R) (by omega)
        (sep_cast hm (by ac_rfl))
    have haEv : (a &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar haSc
    sym =>
      fsteps
      ftactic =>
        refine wp_call_spec hToLn ?_
        dsimp only [vals, Arg.val]
        refine lkNatToLn_of_mem (n := aVal)
          (R := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)
          hwf (by omega) (sep_cast hm (by ac_rfl)) ?_
        intro ha1 st1 m1 hwf1 hExt1 hlen1 hhaNe hda1 hm1
        have hnlOne : lnLimbs 1 = 1 := by
          have hle1 : lnLimbs 1 ≤ 1 := lnLimbs_le_one_iff.mpr (by omega)
          have hpos1 : 0 < lnLimbs 1 := lnLimbs_pos_of_ne_zero (by omega)
          omega
        have hposA : 0 < lnLimbs aVal := lnLimbs_pos_of_ne_zero (by omega)
        have hfree1 : max (lnLimbs aVal) (lnLimbs 1) + 2 ≤ st1.freeLimbs := by
          unfold PoolState.freeLimbs at hfree ⊢
          have := hExt1.2.2.1; omega
        have hscr1 : lnLimbs aVal + lnLimbs 1 + max (lnLimbs aVal) (lnLimbs 1) + 1 ≤
            st1.scratch.length := by
          have := hExt1.2.2.2.1; omega
        sym =>
          fsteps
          ftactic =>
            refine wp_call_spec hLnAdd ?_
            dsimp only [vals, Arg.val]
            refine ⟨st1, aVal, 1,
              MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatMem a aVal ⋆ R,
              hwf1, hda1, lnDenotes_one st1, hlim,
              by rw [hnlOne]; unfold biOpLimbLimit; omega,
              hfree1, hscr1, sep_cast hm1 (by ac_rfl), ?_⟩
            intro hs st2 m2 hwf2 hExt2 _ _ hds2 hm2
            refine wp_call_spec hLnToNat ?_
            dsimp only [vals, Arg.val]
            refine ⟨regs, live, rm, st2, aVal + 1, LkNatMem a aVal ⋆ R,
              hwf2, hds2, sep_cast hm2 (by ac_rfl), ?_⟩
            intro p m3 hout
            dsimp only [wp]
            exact hQ p st2 m3 hwf2 (PoolState.Extends.trans hExt1 hExt2)
              (lkNatOut_cast (by ac_rfl) hout)

private theorem lk_nat_add_fast_path
    {rt pool a b : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {st : PoolState} {aVal bVal : Nat} {R : Mem 64 → Prop}
    (hwf : st.Wf)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ BiPool.At pool st ⋆
      LkNatPairMem a b aVal bVal ⋆ R) m)
    (hQ : ∀ p st' m', st'.Wf → st.Extends st' →
      LkNatOut rt regs live rm (aVal + bVal) p
        (BiPool.At pool st' ⋆ LkNatPairMem a b aVal bVal ⋆ R) m' → Q (p, ()) m')
    (hboth : decide ((a &&& b) &&& (1 : BitVec 64) ≠ (0 : BitVec 64)) = true)
    (hle : BitVec.ule (a >>> (1 : BitVec 64))
      ((9223372036854775807 : BitVec 64) - (b >>> (1 : BitVec 64))) = true) :
    Q ((((a >>> (1 : BitVec 64)) + (b >>> (1 : BitVec 64))) <<< (1 : BitVec 64)) |||
      (1 : BitVec 64), ()) m := by
  have hboth' : (a &&& b) &&& 1#64 ≠ 0#64 := of_decide_eq_true hboth
  have haSc : isTaggedScalar a = true := by
    unfold isTaggedScalar; apply bne_iff_ne.mpr
    intro hz; apply hboth'
    rw [BitVec.and_assoc, BitVec.and_comm b 1#64, ← BitVec.and_assoc, hz, BitVec.zero_and]
  have hbSc : isTaggedScalar b = true := by
    unfold isTaggedScalar; apply bne_iff_ne.mpr
    intro hz; apply hboth'
    rw [BitVec.and_assoc, hz, BitVec.and_zero]
  have getScalar : ∀ {o : BitVec 64} {n : Nat} {F : Mem 64 → Prop},
      isTaggedScalar o = true → (LkNatMem o n ⋆ F) m →
      n ≤ lkMaxSmallNat ∧ (lkUnbox o).toNat = n := by
    intro o n F hsc hmo
    by_cases hleN : n ≤ lkMaxSmallNat
    · obtain ⟨_, _, hU, _⟩ := lkNatMem_scalar_props hleN hmo; exact ⟨hleN, hU⟩
    · obtain ⟨_, _, _, _, _, _, hfl, _⟩ := lkNatMem_mpz_props (by omega) hmo
      rw [hsc] at hfl; exact Bool.noConfusion hfl
  have ⟨haLe, haUnbox, hbLe, hbUnbox⟩ :
      aVal ≤ lkMaxSmallNat ∧ (lkUnbox a).toNat = aVal ∧
      bVal ≤ lkMaxSmallNat ∧ (lkUnbox b).toNat = bVal := by
    rcases sep_or_l.mp (sep_cast hm (by ac_rfl) :
      (LkNatPairMem a b aVal bVal ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
        BiPool.At pool st ⋆ R)) m) with hAlias | hDisj
    · rw [sep_pure_l, sep_pure_l] at hAlias
      obtain ⟨rfl, rfl, hmA⟩ := hAlias
      have ⟨h1, h2⟩ := getScalar haSc hmA
      exact ⟨h1, h2, h1, h2⟩
    · have ⟨h1, h2⟩ := getScalar haSc (sep_cast hDisj (by ac_rfl) :
        (LkNatMem a aVal ⋆ (LkNatMem b bVal ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
          BiPool.At pool st ⋆ R)) m)
      have ⟨h3, h4⟩ := getScalar hbSc (sep_cast hDisj (by ac_rfl) :
        (LkNatMem b bVal ⋆ (LkNatMem a aVal ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
          BiPool.At pool st ⋆ R)) m)
      exact ⟨h1, h2, h3, h4⟩
  have hshA : (a >>> (1 : BitVec 64)).toNat = aVal := by
    simpa [lkUnbox, BitVec.ushiftRight_eq'] using haUnbox
  have hshB : (b >>> (1 : BitVec 64)).toNat = bVal := by
    simpa [lkUnbox, BitVec.ushiftRight_eq'] using hbUnbox
  have hmaxToNat : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = lkMaxSmallNat := by
    rw [BitVec.toNat_ofNat]; unfold lkMaxSmallNat; omega
  have hsub : ((0x7FFFFFFFFFFFFFFF#64 : BitVec 64) - (b >>> (1 : BitVec 64))).toNat =
      lkMaxSmallNat - bVal := by
    rw [BitVec.toNat_sub_of_le]
    · rw [hshB, hmaxToNat]
    · rw [BitVec.le_def, hshB, hmaxToNat]; exact hbLe
  have hle' : (a >>> (1 : BitVec 64)).toNat ≤
      ((0x7FFFFFFFFFFFFFFF#64 : BitVec 64) - (b >>> (1 : BitVec 64))).toNat :=
    of_decide_eq_true hle
  have hsumLe : aVal + bVal ≤ lkMaxSmallNat := by rw [hshA, hsub] at hle'; omega
  have hadd : (a >>> (1 : BitVec 64)) + (b >>> (1 : BitVec 64)) =
      BitVec.ofNat 64 (aVal + bVal) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hshA, hshB, BitVec.toNat_ofNat]
  refine hQ _ st m hwf (PoolState.Extends.refl st) ?_
  unfold LkNatOut
  simp only [hsumLe, ↓reduceIte]
  exact ⟨by rw [hadd, bv64_shl1_or1_eq_lkBox], sep_cast hm (by ac_rfl)⟩

theorem lk_nat_add_wp (Γ : Env)
    (hToLn : Γ.Has "lk_nat_to_ln" lkNatToLnSpec)
    (hLnAdd : Γ.Has "ln_add" lnAddSpec)
    (hLnToNat : Γ.Has "lk_ln_to_nat" lkLnToNatSpec) :
    ∀ xs m Q X, lkNatAddSpec xs m Q X → Func.wp Γ lk_nat_add.body xs m Q X := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q X
    ⟨regs, live, rm, st, aVal, bVal, R, hwf, hlimA, hlimB, hfree, hscr, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_add, lk_nat_add_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_state0 (α := Unit) (fun _ m' => m' = m)
        (fun _ _ _ hmEq => by
          subst hmEq
          refine wp_call_spec hToLn ?_
          dsimp only [vals, Arg.val]
          refine lkNatPairMem_to_ln_left (a := a) (b := b) (aVal := aVal) (bVal := bVal)
            (R := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)
            hwf (by omega) (sep_cast hm (by ac_rfl)) ?_
          intro ha st1 m1 hwf1 hExt1 hlen1 hhaNe hda1 hm1
          have hfree1 : lnLimbs bVal + 2 ≤ st1.freeLimbs := by
            unfold PoolState.freeLimbs at hfree ⊢; have := hExt1.2.2.1; omega
          refine wp_call_spec hToLn ?_
          dsimp only [vals, Arg.val]
          refine lkNatPairMem_to_ln_right (a := a) (b := b) (aVal := aVal) (bVal := bVal)
            (R := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)
            hwf1 hfree1 (sep_cast hm1 (by ac_rfl)) ?_
          intro hb st2 m2 hwf2 hExt2 hlen2 hhbNe hdb2 hm2
          have hfree2 : max (lnLimbs aVal) (lnLimbs bVal) + 2 ≤ st2.freeLimbs := by
            unfold PoolState.freeLimbs at hfree ⊢
            have := hExt1.2.2.1; have := hExt2.2.2.1; omega
          have hscr2 : lnLimbs aVal + lnLimbs bVal + max (lnLimbs aVal) (lnLimbs bVal) + 1 ≤
              st2.scratch.length := by
            have := hExt1.2.2.2.1; have := hExt2.2.2.2.1; omega
          sym =>
            fsteps
            ftactic =>
              refine wp_call_spec hLnAdd ?_
              dsimp only [vals, Arg.val]
              refine ⟨st2, aVal, bVal,
                MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
                LkNatPairMem a b aVal bVal ⋆ R,
                hwf2, LeanNat.Denotes.mono hExt2 hda1, hdb2, hlimA, hlimB, hfree2, hscr2,
                sep_cast hm2 (by ac_rfl), ?_⟩
              intro hs st3 m3 hwf3 hExt3 _ _ hds3 hm3
              refine wp_call_spec hLnToNat ?_
              dsimp only [vals, Arg.val]
              refine ⟨regs, live, rm, st3, aVal + bVal,
                LkNatPairMem a b aVal bVal ⋆ R,
                hwf3, hds3, sep_cast hm3 (by ac_rfl), ?_⟩
              intro p m4 hout
              dsimp only [wp]
              exact hQ p st3 m4 hwf3
                (PoolState.Extends.trans hExt1 (PoolState.Extends.trans hExt2 hExt3))
                (lkNatOut_cast (by ac_rfl) hout))
        (fun J hJ => by
          dsimp only [wp, Op.wp, OpCode.wp, liftCmp, lift2, CmpOp.evalBits, vals, Arg.val]
          exact ⟨fun hboth => ⟨fun hle => lk_nat_add_fast_path hwf hm hQ hboth hle,
            fun _ => hJ () m rfl⟩, fun _ => hJ () m rfl⟩)

end

end LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
