/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.LeanLCNF.Runtime.Ref.BigNumMath
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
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
# FrameCalc WP Soundness Proofs for Direct Raw-Limb `LkMpz` (`ProofsMpzBridge.lean`)

`Γ`-parametric FrameCalc WP soundness proofs (`framecalc.check true`, `<= std3`, `0` `sorry`,
`0` `BiPool` / `LeanNat` dependencies) for direct raw-limb `LkMpz` arbitrary-precision `Nat`
operations (`LK_MAX_SMALL_NAT = 2^63 - 1`):
- Pure inline-scalar canonicality (`lkBox_unbox_small`, `isTaggedScalar_lkBox`,
  `lkNatDenotes_scalar_iff`, `lkNatDenotes_scalar_lt_mpz`).
- Zero-copy `LkMpz` allocation & conversion WPs (`lk_finish_mpz_limbs_wp`, `lk_alloc_mpz_u64_wp`,
  `lk_nat_from_u64_wp`, `lk_nat_to_u64_sat_wp`).
- Direct raw-limb comparison & arithmetic WPs supporting aliased `a = b` and `(2^63-1)+1 -> 2^63`
  promotion (`lk_nat_beq_wp`, `lk_nat_ble_wp`, `lk_mpz_add_u64_wp`, `lk_mpz_add_mpz_wp`,
  `lk_nat_succ_wp`, `lk_nat_add_wp`).
-/

set_option autoImplicit false
set_option Elab.async false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.C0Grind LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.LeanLCNF.Runtime.Ref LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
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

private theorem lkBox_eq_shl1 (x : BitVec 64) :
    (x <<< (1 : BitVec 64)) ||| (1 : BitVec 64) = lkBox x := by
  unfold lkBox; rw [BitVec.shiftLeft_eq']; rfl

private theorem bv64_shr1_toNat {o : BitVec 64} {n : Nat} (h : (lkUnbox o).toNat = n) :
    (o >>> (1 : BitVec 64)).toNat = n := by
  simpa [lkUnbox, BitVec.ushiftRight_eq'] using h

private theorem trimLenLoop_step (xs : List (BitVec 64)) {k : Nat} (hk : k < xs.length) :
    trimLenLoop xs (k + 1) = if xs[k]'hk == 0#64 then trimLenLoop xs k else k + 1 := by
  simp [trimLenLoop, getElem!_pos xs k hk]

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
  unfold limbLenNat
  rw [ite_eq_right (by omega : ¬ limbsVal xs = 0), hlog]
  omega

private theorem limbLenNat_singleton_of_ne_zero {v : BitVec 64} (hne : v ≠ 0#64) :
    limbLenNat v.toNat = 1 := by
  have h := limbLenNat_eq_of_nonzero_last (xs := [v]) (by simp) (by simpa using hne)
  rw [limbsVal_singleton] at h
  exact h.symm

private theorem list_take_set_of_le {α : Type} (xs : List α) (i k : Nat) (v : α) (hki : k ≤ i) :
    (xs.set i v).take k = xs.take k := by
  induction xs generalizing i k with
  | nil => rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      cases i with
      | zero => omega
      | succ i' => simp [List.set, List.take, ih i' k' (by omega)]

private theorem limbsVal_take_set_succ (xs : List (BitVec 64)) {i : Nat} (v : BitVec 64)
    (hi : i < xs.length) :
    limbsVal ((xs.set i v).take (i + 1)) = limbsVal (xs.take i) + 2 ^ (64 * i) * v.toNat := by
  have hlenSet : i < (xs.set i v).length := by simpa using hi
  rw [limbsVal_take_succ hlenSet, list_take_set_of_le xs i i v (Nat.le_refl _),
    List.getElem_set_self]

private theorem limbsVal_set_top {xs : List (BitVec 64)} {n rhs : Nat} {c : Bool}
    (hlen : xs.length = n + 1)
    (hinv : limbsVal (xs.take n) + (if c then 1 else 0) * 2 ^ (64 * n) = rhs) :
    limbsVal (xs.set n (BitVec.ofNat 64 c.toNat)) = rhs := by
  have h1 := limbsVal_take_set_succ xs (i := n) (BitVec.ofNat 64 c.toNat) (by omega)
  rw [List.take_of_length_le (by simp [hlen])] at h1
  have hc : (BitVec.ofNat 64 c.toNat).toNat = if c then 1 else 0 := by cases c <;> rfl
  rw [h1, hc, Nat.mul_comm (2 ^ (64 * n)), hinv]

private theorem addc_limbs_step {outP aP bP : Nat} {va vb s : BitVec 64} {carry co : Bool}
    {i : Nat}
    (hInv : outP + (if carry then 1 else 0) * 2 ^ (64 * i) = aP + bP)
    (haddc : co.toNat * 2 ^ 64 + s.toNat = va.toNat + vb.toNat + carry.toNat) :
    (outP + 2 ^ (64 * i) * s.toNat) + (if co then 1 else 0) * 2 ^ (64 * (i + 1)) =
      (aP + 2 ^ (64 * i) * va.toNat) + (bP + 2 ^ (64 * i) * vb.toNat) := by
  have hc1 : (if carry then 1 else 0) = carry.toNat := by cases carry <;> rfl
  have hc2 : (if co then 1 else 0) = co.toNat := by cases co <;> rfl
  rw [hc1] at hInv
  rw [hc2, show 2 ^ (64 * (i + 1)) = 2 ^ (64 * i) * 2 ^ 64 by
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]]
  calc (outP + 2 ^ (64 * i) * s.toNat) + co.toNat * (2 ^ (64 * i) * 2 ^ 64)
      = outP + (2 ^ (64 * i) * (co.toNat * 2 ^ 64) + 2 ^ (64 * i) * s.toNat) := by ac_rfl
    _ = outP + 2 ^ (64 * i) * (co.toNat * 2 ^ 64 + s.toNat) := by rw [← Nat.mul_add]
    _ = outP + 2 ^ (64 * i) * (va.toNat + vb.toNat + carry.toNat) := by rw [haddc]
    _ = (outP + carry.toNat * 2 ^ (64 * i)) +
          2 ^ (64 * i) * va.toNat + 2 ^ (64 * i) * vb.toNat := by
        rw [Nat.mul_add, Nat.mul_add]; ac_rfl
    _ = (aP + bP) + 2 ^ (64 * i) * va.toNat + 2 ^ (64 * i) * vb.toNat := by rw [hInv]
    _ = (aP + 2 ^ (64 * i) * va.toNat) + (bP + 2 ^ (64 * i) * vb.toNat) := by ac_rfl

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
    · exact Bool.noConfusion (haSc.symm.trans (hHeap a e hHa))
  have hnb : lkMaxSmallNat < nb := by
    rcases hb with ⟨_, rfl⟩ | ⟨hgt, _⟩
    · exact Bool.noConfusion ((isTaggedScalar_lkBox (BitVec.ofNat 64 nb)).symm.trans hbMpz)
    · exact hgt
  omega

/-! ## 3. Direct Raw-Limb `LkMpz` Specifications (`0` `BiPool` / `LeanNat`) -/

/-- Spatial footprint of one canonical `LkObj` `Nat` (`emp` for scalar `≤ 2^63 - 1`, or owned
24B `LkMpz` with `< 0x0FFFFFFF` limbs and non-zero top limb for `> 2^63 - 1`). -/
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
        limbs.length < lkMaxMpzLimbs ∧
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
  rcases h1 with ⟨hle1, rfl⟩ | ⟨_, e1, _, _, _, ls1, _, hH1, _, hpay1, _, _, _, _, hval1⟩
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
      ∀ ma ms md ls lc, o.pay = .mpz ma ms md ls lc → ls.length < lkMaxMpzLimbs)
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
      have hlenMax := hlim ma ms md ls lc hpay
      rw [lkHeapObjsMem_split_mem H hndP hmem hHo] at hm0
      refine ⟨lkHeapObjsMem H (ps.erase o) ⋆ G, ?_⟩
      have hnot : ¬ n ≤ lkMaxSmallNat := by omega
      unfold LkNatMem; simp only [hnot, ↓reduceIte]
      exact sep_mono (fun _ hf => ⟨e, ma, ms, md, ls, lc, hsc, hpay, hwfPay, hmd, hlenMax,
        hpos, htop, hval, hf⟩) (sep_cast hm0 (by ac_rfl))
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
      have hlenMaxA := hlimA maA msA mdA lsA lcA hpayA
      rw [lkHeapObjsMem_split_mem H hnd hmemA hHa] at hm
      have hnotA : ¬ aVal ≤ lkMaxSmallNat := by omega
      have hA_mem : (LkNatMem a aVal ⋆ (lkHeapObjsMem H (addrs.erase a) ⋆ F)) m := by
        unfold LkNatMem; simp only [hnotA, ↓reduceIte]
        exact sep_mono (fun _ hf => ⟨eA, maA, msA, mdA, lsA, lcA, hscA, hpayA, hwfA, hmdA,
          hlenMaxA, hposA, htopA, hvalA, hf⟩) (sep_cast hm (by ac_rfl))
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
        have hlenMaxB := hlimB maB msB mdB lsB lcB hpayB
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
            hlenMaxB, hposB, htopB, hvalB, hf⟩) hA_re
        exact sep_cast hB_mem (by ac_rfl)

/-- Unified postcondition for functions producing a canonical `LkObj` `Nat` (`resVal ≤ 2^63 - 1`
boxed inline, else OOM `0#64` or fresh 24B `LkMpz` denoting `resVal`). -/
@[expose] def LkNatOut (rt : BitVec 64) (regs : List RegionEntry) (live : AllocMap)
    (rm : LkRtMeta) (resVal : Nat) (p : BitVec 64) (F : Mem 64 → Prop) (m' : Mem 64) : Prop :=
  if resVal ≤ lkMaxSmallNat then
    p = lkBox (BitVec.ofNat 64 resVal) ∧
    ∃ regs', SameRegionsGeom regs regs' ∧ (MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆ F) m'
  else
    (p = 0#64 ∧
     ∃ regs', SameRegionsGeom regs regs' ∧
       (MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆ F) m') ∨
    (∃ (regs' : List RegionEntry) (lp : BitVec 64) (limbs : List (BitVec 64)) (lcap zcap : Nat),
       SameRegionsGeom regs regs' ∧ p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
       lp ≠ 0#64 ∧ lp ≠ p ∧ lp.toNat % 16 = 0 ∧ limbs.length = limbLenNat resVal ∧
       0 < limbs.length ∧ limbs[limbs.length - 1]! ≠ 0#64 ∧ limbsVal limbs = resVal ∧
       limbs.length * 8 ≤ lcap ∧ 24 ≤ zcap ∧ live lp = none ∧ live p = none ∧
       (MultiHeapInv rt regs' (AllocMap.insert (AllocMap.insert live lp lcap) p zcap) ⋆
        lkRtMetaMem rt
          { rm with
              liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat
              liveMpzLimbs := (BitVec.ofNat 64 rm.liveMpzLimbs + 1#64).toNat } ⋆
        LkHeapObj.atPtr p
          { hdr := lkMkMpzHdr, cap := zcap
            pay := .mpz (BitVec.ofNat 32 limbs.length)
                     (BitVec.ofNat 32 limbs.length) lp limbs lcap } ⋆ F) m')

/-- `lk_finish_mpz_limbs(rt, lp, nlimbs)`: zero-copy trim/demote/wrap of a fresh limb buffer. -/
@[expose] def lkFinishMpzLimbsSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, lp, nlimbs, ()) m Q _ =>
    ∃ (regs regs1 : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (dstXs : List (BitVec 64)) (lcap resVal : Nat) (R : Mem 64 → Prop),
      SameRegionsGeom regs regs1 ∧ lp ≠ 0#64 ∧ lp.toNat % 16 = 0 ∧ live lp = none ∧
      nlimbs.toNat = dstXs.length ∧ dstXs.length ≤ lkMaxMpzLimbs ∧
      dstXs.length * 8 ≤ lcap ∧ lcap ≤ 2 ^ 64 ∧ limbsVal dstXs = resVal ∧
      (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆
       array64 lp dstXs ⋆
       region (lp + BitVec.ofNat 64 (dstXs.length * 8)) (lcap - dstXs.length * 8) ⋆ R) m ∧
      ∀ p m', LkNatOut rt regs live rm resVal p R m' → Q (p, ()) m'

/-- `lk_alloc_mpz_u64(rt, val)`: allocates a 1-limb 24B `LkMpz`, freeing `lp` on header OOM. -/
@[expose] def lkAllocMpzU64Spec : Spec [i64, i64] [i64] :=
  fun (rt, val, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      ∀ p m',
        ((p = 0#64 ∧
          ∃ regs', SameRegionsGeom regs regs' ∧
            (MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆ R) m') ∨
         (∃ (regs' : List RegionEntry) (lp : BitVec 64) (lcap zcap : Nat),
            SameRegionsGeom regs regs' ∧ p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
            lp ≠ 0#64 ∧ lp ≠ p ∧ lp.toNat % 16 = 0 ∧ 8 ≤ lcap ∧ 24 ≤ zcap ∧
            live lp = none ∧ live p = none ∧
            (MultiHeapInv rt regs' (AllocMap.insert (AllocMap.insert live lp lcap) p zcap) ⋆
             lkRtMetaMem rt
               { rm with
                   liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat
                   liveMpzLimbs := (BitVec.ofNat 64 rm.liveMpzLimbs + 1#64).toNat } ⋆
             LkHeapObj.atPtr p
               { hdr := lkMkMpzHdr, cap := zcap, pay := .mpz 1#32 1#32 lp [val] lcap } ⋆ R) m')) →
        Q (p, ()) m'

/-- `lk_nat_beq(pool, a, b) -> (aVal = bVal ? 1 : 0)` (`0` `BiPool` usage, aliased `a = b` safe). -/
@[expose] def lkNatBeqSpec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, a, b, ()) m Q _ =>
    ∃ (aVal bVal : Nat) (R : Mem 64 → Prop),
      (LkNatPairMem a b aVal bVal ⋆ R) m ∧ Q (if aVal = bVal then 1#64 else 0#64, ()) m

/-- `lk_nat_ble(pool, a, b) -> (aVal ≤ bVal ? 1 : 0)` (`0` `BiPool` usage, aliased `a = b` safe). -/
@[expose] def lkNatBleSpec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, a, b, ()) m Q _ =>
    ∃ (aVal bVal : Nat) (R : Mem 64 → Prop),
      (LkNatPairMem a b aVal bVal ⋆ R) m ∧ Q (if aVal ≤ bVal then 1#64 else 0#64, ()) m

/-- `lk_mpz_add_u64(rt, a, v) -> canonical LkObj(aVal + v.toNat)` directly over `za->mp_d`. -/
@[expose] def lkMpzAddU64Spec : Spec [i64, i64, i64] [i64] :=
  fun (rt, a, v, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal : Nat) (R : Mem 64 → Prop),
      lkMaxSmallNat < aVal ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatMem a aVal ⋆ R) m ∧
      ∀ p m', LkNatOut rt regs live rm (aVal + v.toNat) p (LkNatMem a aVal ⋆ R) m' → Q (p, ()) m'

/-- `lk_mpz_add_mpz(rt, a, b) -> canonical LkObj(aVal + bVal)` directly over `mp_d` limbs. -/
@[expose] def lkMpzAddMpzSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (aVal bVal : Nat) (R : Mem 64 → Prop),
      lkMaxSmallNat < aVal ∧ lkMaxSmallNat < bVal ∧ limbLenNat bVal ≤ limbLenNat aVal ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R) m ∧
      ∀ p m',
        LkNatOut rt regs live rm (aVal + bVal) p (LkNatPairMem a b aVal bVal ⋆ R) m' → Q (p, ()) m'

/-- `lk_nat_succ(rt, pool, a) -> canonical LkObj(aVal + 1)` (`0` `BiPool` usage, `pool` ignored). -/
@[expose] def lkNatSuccSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, _pool, a, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (aVal : Nat) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatMem a aVal ⋆ R) m ∧
      ∀ p m', LkNatOut rt regs live rm (aVal + 1) p (LkNatMem a aVal ⋆ R) m' → Q (p, ()) m'

/-- `lk_nat_add(rt, pool, a, b) -> canonical LkObj(aVal + bVal)` (`0` `BiPool` usage). -/
@[expose] def lkNatAddSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (aVal bVal : Nat) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ LkNatPairMem a b aVal bVal ⋆ R) m ∧
      ∀ p m',
        LkNatOut rt regs live rm (aVal + bVal) p (LkNatPairMem a b aVal bVal ⋆ R) m' → Q (p, ()) m'

theorem lkFinishMpzLimbsSpec_xfree : lkFinishMpzLimbsSpec.XFree := by xfree
theorem lkAllocMpzU64Spec_xfree : lkAllocMpzU64Spec.XFree := by xfree
theorem lkNatBeqSpec_xfree : lkNatBeqSpec.XFree := by xfree
theorem lkNatBleSpec_xfree : lkNatBleSpec.XFree := by xfree
theorem lkMpzAddU64Spec_xfree : lkMpzAddU64Spec.XFree := by xfree
theorem lkMpzAddMpzSpec_xfree : lkMpzAddMpzSpec.XFree := by xfree
theorem lkNatSuccSpec_xfree : lkNatSuccSpec.XFree := by xfree
theorem lkNatAddSpec_xfree : lkNatAddSpec.XFree := by xfree

end

/-! ## 4. Private Helper Lemmas for `LkNatMem` & `LkNatPairMem` -/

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
      limbs.length < lkMaxMpzLimbs ∧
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
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hm
  exact ⟨e, mpAlloc, mpSize, mpD, limbs, limbCap, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private theorem lkNatMem_of_mpz {o : BitVec 64} {n : Nat} {e : LkHeapObj}
    {mpAlloc mpSize : BitVec 32} {mpD : BitVec 64} {limbs : List (BitVec 64)} {limbCap : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hgt : lkMaxSmallNat < n) (hsc : isTaggedScalar o = false)
    (hpay : e.pay = .mpz mpAlloc mpSize mpD limbs limbCap) (hwf : e.pay.Wf e.hdr e.cap)
    (hmpD : mpD ≠ 0#64) (hlenMax : limbs.length < lkMaxMpzLimbs)
    (hpos : 0 < limbs.length) (htop : limbs[limbs.length - 1]! ≠ 0#64)
    (hval : limbsVal limbs = n) (hm : (e.atPtr o ⋆ R) m) :
    (LkNatMem o n ⋆ R) m := by
  have hnot : ¬ n ≤ lkMaxSmallNat := by omega
  unfold LkNatMem
  simp only [hnot, ↓reduceIte]
  exact sep_mono (fun _ hf =>
    ⟨e, mpAlloc, mpSize, mpD, limbs, limbCap, hsc, hpay, hwf, hmpD, hlenMax, hpos, htop,
      hval, hf⟩) hm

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
  · obtain ⟨_, haSc, haU, _⟩ :=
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
  · obtain ⟨eA, _, _, _, _, _, haSc, _, _, _, _, _, _, _, hmA⟩ :=
      lkNatMem_mpz_props (o := a) (n := aVal) (R := LkNatMem a bVal ⋆ R) (by omega)
        (sep_cast hm (by ac_rfl))
    by_cases hb : bVal ≤ lkMaxSmallNat
    · obtain ⟨_, hbSc, _, _⟩ :=
        lkNatMem_scalar_props (o := a) (n := bVal) (R := eA.atPtr a ⋆ R) hb
          (sep_cast hmA (by ac_rfl))
      rw [haSc] at hbSc; exact Bool.noConfusion hbSc
    · obtain ⟨eB, _, _, _, _, _, _, _, _, _, _, _, _, _, hmB⟩ :=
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

theorem lk_finish_mpz_limbs_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) :
    ∀ xs m Q X, lkFinishMpzLimbsSpec xs m Q X →
      Func.wp Γ lk_finish_mpz_limbs.body xs m Q X := by
  rintro ⟨rt, lp, nlimbs, ⟨⟩⟩ m Q X
    ⟨regs, regs1, live, rm, dstXs, lcap, resVal, R, hgeom1, hlpNe, hlpMod, hlpNone,
     hnLen, hlenMax, hlcapGe, hlcapFit, hval, hm, hQ⟩
  dsimp only [Func.wp, lk_finish_mpz_limbs, lk_finish_mpz_limbs_body]
  let tn := trimLenLoop dstXs dstXs.length
  have htnLe : tn ≤ dstXs.length := trimLenLoop_le dstXs dstXs.length
  have htnVal : limbsVal (dstXs.take tn) = resVal := by
    have h := limbsVal_trimLenLoop dstXs dstXs.length (Nat.le_refl _)
    rwa [List.take_length, hval] at h
  have hfit8 : dstXs.length * 8 < 2 ^ 64 := by unfold lkMaxMpzLimbs at hlenMax; omega
  have htnToNat : (BitVec.ofNat 64 tn).toNat = tn := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMax; omega)]
  sym =>
    fsteps_nogrp
    ftactic =>
      change wp _ _ _ (.group _ _) _
      refine wp_join_group
        (fun (p : Tup Val [i64]) mJ => p.1 = BitVec.ofNat 64 tn ∧ mJ = m)
        (fun _ ⟨nBv, ⟨⟩⟩ mJ ⟨hnEq, hmEq⟩ => ?_)
        (fun J hJ => ?_)
      · dsimp only at hnEq; subst hnEq; subst mJ
        by_cases htn0 : tn = 0
        · have hbv0 : BitVec.ofNat 64 tn = 0#64 := by simp [htn0]
          have hres0 : resVal = 0 := by rw [← htnVal, htn0]; rfl
          rw [hbv0]
          sym =>
            fsteps_nogrp
            ftactic =>
              have hmReg : (region lp lcap ⋆
                  (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                   lkRtMetaMem rt rm ⋆ R)) m :=
                array64_tail_to_region hlcapGe hlcapFit (sep_cast hm (by ac_rfl))
              refine wp_call_spec hFree ?_
              dsimp only [vals, Arg.val]
              refine ⟨regs1, AllocMap.insert live lp lcap, lkRtMetaMem rt rm ⋆ R, ?_⟩
              simp only [hlpNe, ↓reduceIte]
              refine ⟨lcap, AllocMap.insert_self live lp lcap, by framecalc using hmReg, ?_⟩
              intro regs2 m2 hgeom2 hm2
              dsimp only [wp]
              rw [AllocMap.erase_insert_of_none hlpNone] at hm2
              refine hQ 1#64 m2 ?_
              unfold LkNatOut
              simp only [hres0, show 0 ≤ lkMaxSmallNat by unfold lkMaxSmallNat; omega, ↓reduceIte]
              exact ⟨by decide, regs2, sameRegionsGeom_trans hgeom1 hgeom2,
                sep_cast hm2 (by ac_rfl)⟩
        · have hbvNe0 : BitVec.ofNat 64 tn ≠ 0#64 := fun h => htn0 (by
            have := congrArg BitVec.toNat h; simpa [htnToNat] using this)
          have htnPos : 0 < tn := Nat.pos_of_ne_zero htn0
          have htopNz : dstXs[tn - 1]! ≠ 0#64 := trimLenLoop_nonzero dstXs dstXs.length htnPos
          sym =>
            fsteps_nogrp
            ftactic =>
              change wp _ _ _ (.group _ _) _
              refine wp_join_group (fun _ m1 => m1 = m ∧ lkMaxSmallNat < resVal)
                (fun _ _ m1 ⟨hm1Eq, hgtSmall⟩ => ?_)
                (fun J1 hJ1 => ?_)
              · subst m1
                have hnotGtMax : ¬ (0x0FFFFFFF : Nat) < (BitVec.ofNat 64 tn).toNat := by
                  rw [htnToNat]; unfold lkMaxMpzLimbs at hlenMax; omega
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_spec hMalloc ?_
                    dsimp only [vals, Arg.val]
                    refine ⟨regs1, AllocMap.insert live lp lcap,
                      lkRtMetaMem rt rm ⋆ array64 lp dstXs ⋆
                      region (lp + BitVec.ofNat 64 (dstXs.length * 8))
                        (lcap - dstXs.length * 8) ⋆ R,
                      by framecalc using hm, ?_⟩
                    rintro zp m2 (⟨rfl, _, hm2⟩ |
                      ⟨regs2, zcap, hgeom2, hzpNe, hzpMod, h24le, _, _, _, hzpFit, hzpNone, hm2⟩)
                    · sym =>
                        fsteps_nogrp
                        ftactic =>
                          have hm2Reg : (region lp lcap ⋆
                              (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                               lkRtMetaMem rt rm ⋆ R)) m2 :=
                            array64_tail_to_region hlcapGe hlcapFit (sep_cast hm2 (by ac_rfl))
                          refine wp_call_spec hFree ?_
                          dsimp only [vals, Arg.val]
                          refine ⟨regs1, AllocMap.insert live lp lcap, lkRtMetaMem rt rm ⋆ R, ?_⟩
                          simp only [hlpNe, ↓reduceIte]
                          refine ⟨lcap, AllocMap.insert_self live lp lcap,
                            by framecalc using hm2Reg, ?_⟩
                          intro regs3 m3 hgeom3 hm3
                          dsimp only [wp]
                          rw [AllocMap.erase_insert_of_none hlpNone] at hm3
                          refine hQ 0#64 m3 ?_
                          unfold LkNatOut
                          simp only [show ¬ resVal ≤ lkMaxSmallNat by omega, ↓reduceIte]
                          exact Or.inl ⟨trivial, regs3,
                            sameRegionsGeom_trans hgeom1 hgeom3, sep_cast hm3 (by ac_rfl)⟩
                    · have hlpNeZp : lp ≠ zp := fun heq => by
                        subst heq; rw [AllocMap.insert_self] at hzpNone; nomatch hzpNone
                      have hzpNoneLive : live zp = none := by
                        rwa [AllocMap.insert_ne live (Ne.symm hlpNeZp)] at hzpNone
                      have hzpSc : isTaggedScalar zp = false := isTaggedScalar_of_mod16 hzpMod
                      have hm2Shr : (array64 lp (dstXs.take tn) ⋆
                          region (lp + BitVec.ofNat 64 (tn * 8)) (lcap - tn * 8) ⋆
                          (region zp zcap ⋆
                           MultiHeapInv rt regs2
                             (AllocMap.insert (AllocMap.insert live lp lcap) zp zcap) ⋆
                           lkRtMetaMem rt rm ⋆ R)) m2 :=
                        array64_shrink_prefix htnLe hlcapGe hlcapFit (sep_cast hm2 (by ac_rfl))
                      obtain ⟨zw0, zw1, zw2, zw3, hm2b⟩ :=
                        region_split_mpz_hdr (p := zp) (cap := zcap)
                          (R := array64 lp (dstXs.take tn) ⋆
                            region (lp + BitVec.ofNat 64 (tn * 8)) (lcap - tn * 8) ⋆
                            MultiHeapInv rt regs2
                              (AllocMap.insert (AllocMap.insert live lp lcap) zp zcap) ⋆
                            lkRtMetaMem rt rm ⋆ R)
                          h24le (by omega) (sep_cast hm2Shr (by ac_rfl))
                      clear hm2 hm2Shr
                      unfold lkRtMetaMem at hm2b
                      have htkLen : (dstXs.take tn).length = tn := List.length_take_of_le htnLe
                      have htkTop : (dstXs.take tn)[(dstXs.take tn).length - 1]! ≠ 0#64 := by
                        rw [htkLen, getElem!_pos (dstXs.take tn) (tn - 1) (by rw [htkLen]; omega),
                          List.getElem_take]
                        simpa [getElem!_pos dstXs (tn - 1) (by omega)] using htopNz
                      have hlimbLen : (dstXs.take tn).length = limbLenNat resVal := by
                        rw [← htnVal]
                        exact limbLenNat_eq_of_nonzero_last (by rw [htkLen]; omega) htkTop
                      sym =>
                        fsteps
                        ftactic =>
                          rename_i m3 hm3
                          unfold LkNatOut
                          simp only [show ¬ resVal ≤ lkMaxSmallNat by omega, ↓reduceIte]
                          refine Or.inr ⟨regs2, lp, dstXs.take tn, lcap, zcap,
                            sameRegionsGeom_trans hgeom1 hgeom2,
                            hzpNe, hzpSc, hzpMod, hlpNe, hlpNeZp, hlpMod,
                            hlimbLen, by rw [htkLen]; omega, htkTop, htnVal,
                            by rw [htkLen]; omega, h24le, hlpNone, hzpNoneLive, ?_⟩
                          unfold lkRtMetaMem LkHeapObj.atPtr LkObjPayload.atPtr
                          rw [LeanObjHdr.bytesRep_atPtr_eq_cell64, lkMkMpzHdr_toWord]
                          simp only [hlpNe, ↓reduceIte, htkLen]
                          framecalc using hm3
              · by_cases htn1 : tn = 1
                · have hbv1 : BitVec.ofNat 64 tn = 1#64 := by simp [htn1]
                  have h0Lt : 0 < dstXs.length := by omega
                  let v0 := dstXs[0]'h0Lt
                  have hvalV0 : resVal = v0.toNat := by
                    rw [← htnVal, htn1, list_take_succ_append h0Lt]; simp [v0]
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hvLe : v0.toNat ≤ lkMaxSmallNat := by
                          dsimp only [v0]; unfold lkMaxSmallNat; c0_grind
                        have hmReg : (region lp lcap ⋆
                            (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                             lkRtMetaMem rt rm ⋆ R)) m :=
                          array64_tail_to_region hlcapGe hlcapFit (sep_cast hm (by ac_rfl))
                        refine wp_call_spec hFree ?_
                        dsimp only [vals, Arg.val]
                        refine ⟨regs1, AllocMap.insert live lp lcap, lkRtMetaMem rt rm ⋆ R, ?_⟩
                        simp only [hlpNe, ↓reduceIte]
                        refine ⟨lcap, AllocMap.insert_self live lp lcap,
                          by framecalc using hmReg, ?_⟩
                        intro regs2 m2 hgeom2 hm2
                        sym =>
                          fsteps
                          ftactic =>
                            rw [AllocMap.erase_insert_of_none hlpNone] at hm2
                            unfold LkNatOut
                            simp only [hvalV0, hvLe, ↓reduceIte]
                            have hvEq : BitVec.ofNat 64 v0.toNat = v0 := by simp
                            exact ⟨by rw [hvEq]; exact lkBox_eq_shl1 v0,
                              regs2, sameRegionsGeom_trans hgeom1 hgeom2,
                              sep_cast hm2 (by ac_rfl)⟩
                    · ftactic =>
                        have hvGt : lkMaxSmallNat < v0.toNat := by
                          dsimp only [v0]; unfold lkMaxSmallNat; c0_grind
                        exact ⟨rfl, by omega⟩
                · have hbvNe1 : BitVec.ofNat 64 tn ≠ 1#64 := fun h => htn1 (by
                    have := congrArg BitVec.toNat h; simpa [htnToNat] using this)
                  have htkLen : (dstXs.take tn).length = tn := List.length_take_of_le htnLe
                  have htkNe : dstXs.take tn ≠ [] :=
                    List.ne_nil_of_length_pos (by rw [htkLen]; omega)
                  have htkLast : (dstXs.take tn).getLast htkNe ≠ 0#64 := by
                    have hidx : (dstXs.take tn).length - 1 < (dstXs.take tn).length := by
                      rw [htkLen]; omega
                    rw [List.getLast_eq_getElem]
                    have hge : (dstXs.take tn)[(dstXs.take tn).length - 1]'hidx =
                        dstXs[tn - 1]'(by omega) := by simp [List.getElem_take, htkLen]
                    rw [hge]; simpa [getElem!_pos dstXs (tn - 1) (by omega)] using htopNz
                  have hge64 : 2 ^ 64 ≤ resVal := by
                    rw [← htnVal]
                    have h1 := limbsVal_ge_pow_of_nonzero_last htkNe htkLast
                    rw [htkLen] at h1
                    exact Nat.le_trans
                      (Nat.pow_le_pow_right (by decide) (by omega : 64 ≤ 64 * (tn - 1))) h1
                  have hgtSmall : lkMaxSmallNat < resVal := by unfold lkMaxSmallNat; omega
                  sym => fsteps; ftactic => exact ⟨rfl, hgtSmall⟩
      · change wp _ _ _ (.group _ _) _
        refine wp_while_record (ts := [i64]) (α := BitVec 64)
          (fun n => (n, ())) (fun n => n.toNat)
          (fun n => n.toNat ≤ dstXs.length ∧ trimLenLoop dstXs n.toNat = tn)
          (fun _ => emp) (fun m' => m' = m)
          (fun _L hL => by
            dsimp only [wp, vals, Arg.val]
            exact hL nlimbs m ⟨by omega, by rw [hnLen]⟩ (by rw [emp_sep]))
          fun _L n m1 ⟨hnLe, htrimEq⟩ hm1 ih => ?_
        rw [emp_sep] at hm1; subst m1; dsimp only [Blocks.get]
        by_cases hnpos : 0 < n.toNat
        · have hugt : (0#64 : BitVec 64).ult n = true := by unfold BitVec.ult; simp [hnpos]
          have hn1 : (n - 1#64).toNat = n.toNat - 1 := by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
              show (1#64 : BitVec 64).toNat = 1 from rfl]
          have hn1Lt : n.toNat - 1 < dstXs.length := by omega
          have hstepTrim := trimLenLoop_step dstXs hn1Lt
          rw [Nat.sub_add_cancel hnpos] at hstepTrim
          have hmul8 : lp + (n - 1#64) * 8#64 = lp + BitVec.ofNat 64 (8 * (n.toNat - 1)) := by
            congr 1; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_mul, hn1, show (8#64 : BitVec 64).toNat = 8 from rfl,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mul_comm]
          have hld : loadVal m i64 (lp + (n - 1#64) * 8#64) = some (dstXs[n.toNat - 1]'hn1Lt) := by
            rw [hmul8]
            exact loadVal_array64
              (R := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                lkRtMetaMem rt rm ⋆
                region (lp + BitVec.ofNat 64 (dstXs.length * 8)) (lcap - dstXs.length * 8) ⋆ R)
              hn1Lt (by framecalc using hm)
          refine FC.Head.head_wp_cmp_ugt rfl rfl
            ⟨fun _ => FC.Head.head_wp_sub rfl rfl
              (FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl ⟨_, hld, ?_⟩)),
             fun hf => absurd (hugt.symm.trans hf) (by decide)⟩
          by_cases hnz : (dstXs[n.toNat - 1]'hn1Lt) ≠ 0#64
          · have hneB : ((dstXs[n.toNat - 1]'hn1Lt) != 0#64) = true := bne_iff_ne.mpr hnz
            rw [hstepTrim, beq_eq_false_iff_ne.mpr hnz] at htrimEq
            simp only [Bool.false_eq_true, ↓reduceIte] at htrimEq
            exact FC.Head.head_wp_cmp_ne rfl rfl
              ⟨fun _ => by
                dsimp only [wp, vals, Arg.val]
                exact hJ (n, ()) m ⟨BitVec.eq_of_toNat_eq (by rw [htnToNat, htrimEq]), rfl⟩,
               fun hf => absurd (hneB.symm.trans hf) (by decide)⟩
          · have hz : (dstXs[n.toNat - 1]'hn1Lt) = 0#64 := Classical.not_not.mp hnz
            have hneB : ((dstXs[n.toNat - 1]'hn1Lt) != 0#64) = false := by simp [hz]
            rw [hstepTrim, beq_iff_eq.mpr hz] at htrimEq
            simp only [↓reduceIte] at htrimEq
            exact FC.Head.head_wp_cmp_ne rfl rfl
              ⟨fun ht => absurd (ht.symm.trans hneB) (by decide),
               fun _ => FC.Head.head_wp_sub rfl rfl
                 (ih (n - 1#64) m (by rw [hn1]; omega)
                   ⟨by rw [hn1]; omega, by rwa [hn1]⟩ (by rw [emp_sep]))⟩
        · have hugt : (0#64 : BitVec 64).ult n = false := by unfold BitVec.ult; simp [hnpos]
          have hn0 : n.toNat = 0 := by omega
          rw [hn0, show trimLenLoop dstXs 0 = 0 from rfl] at htrimEq
          exact FC.Head.head_wp_cmp_ugt rfl rfl
            ⟨fun ht => absurd (ht.symm.trans hugt) (by decide),
             fun _ => by
               dsimp only [wp, vals, Arg.val]
               exact hJ (n, ()) m ⟨BitVec.eq_of_toNat_eq (by simp [hn0, ← htrimEq]), rfl⟩⟩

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
        rw [lkBox_eq_shl1]; exact hspec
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
          · have hsat : lkNatToU64Sat (limbsVal [l0]) = l0 := by
              rw [limbsVal_singleton]
              simp [lkNatToU64Sat, l0.isLt]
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
          have hsat : lkNatToU64Sat (limbsVal limbs) = 0xFFFFFFFFFFFFFFFF#64 := by
            unfold lkNatToU64Sat
            simp [show ¬ limbsVal limbs < 2 ^ 64 by omega]
          rw [hsat] at hQ
          exact hQ

/-! ## 6. Direct Raw-Limb Comparison & Arithmetic WP Proofs -/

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
    · obtain ⟨eA, maA, msA, mdA, lsA, lcA, haSc, hpayA, hwfA, hmdA, hlenMaxA, hposA, htopA,
        hvalA, hmA⟩ := lkNatMem_mpz_props (o := a) (n := aVal) (R := LkNatMem b bVal ⋆ R)
          (by omega) (sep_cast hDisj (by ac_rfl))
      have haEv : (a &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar haSc
      by_cases hb : bVal ≤ lkMaxSmallNat
      · obtain ⟨_, hbSc, _, _⟩ :=
          lkNatMem_scalar_props (o := b) (R := eA.atPtr a ⋆ R) hb (sep_cast hmA (by ac_rfl))
        have hbOdd : (b &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hbSc
        have hne : aVal ≠ bVal := by omega
        sym => fsteps; tactic => simpa [hne] using hQ
      · obtain ⟨eB, maB, msB, mdB, lsB, lcB, hbSc, hpayB, hwfB, hmdB, hlenMaxB, hposB, htopB,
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
          have hfitA : lsA.length * 8 < 2 ^ 64 := by unfold lkMaxMpzLimbs at hlenMaxA; omega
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
    · obtain ⟨eA, maA, msA, mdA, lsA, lcA, haSc, hpayA, hwfA, hmdA, hlenMaxA, hposA, htopA,
        hvalA, hmA⟩ := lkNatMem_mpz_props (o := a) (n := aVal) (R := LkNatMem b bVal ⋆ R)
          (by omega) (sep_cast hDisj (by ac_rfl))
      have haEv : (a &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar haSc
      by_cases hb : bVal ≤ lkMaxSmallNat
      · obtain ⟨_, hbSc, _, _⟩ :=
          lkNatMem_scalar_props (o := b) (R := eA.atPtr a ⋆ R) hb (sep_cast hmA (by ac_rfl))
        have hbOdd : (b &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hbSc
        have hgt : ¬ aVal ≤ bVal := by omega
        sym => fsteps; tactic => simpa [hgt] using hQ
      · obtain ⟨eB, maB, msB, mdB, lsB, lcB, hbSc, hpayB, hwfB, hmdB, hlenMaxB, hposB, htopB,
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
          have hfitA : lsA.length * 8 < 2 ^ 64 := by unfold lkMaxMpzLimbs at hlenMaxA; omega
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

theorem lk_mpz_add_u64_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec) :
    ∀ xs m Q X, lkMpzAddU64Spec xs m Q X → Func.wp Γ lk_mpz_add_u64.body xs m Q X := by
  rintro ⟨rt, a, v, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, R, hgtA, hm, hQ⟩
  dsimp only [Func.wp, lk_mpz_add_u64, lk_mpz_add_u64_body]
  obtain ⟨eA, maA, msA, mdA, lsA, lcA, haSc, hpayA, hwfA, hmdA, hlenMaxA, hposA, htopA,
    hvalA, hmA⟩ :=
    lkNatMem_mpz_props (o := a) (n := aVal)
      (R := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) hgtA (sep_cast hm (by ac_rfl))
  have hszA : msA.toNat = lsA.length := by rw [hpayA] at hwfA; exact (hwfA.2.2.2.2 hmdA).1
  have hna64 : (msA.setWidth 64).toNat = lsA.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msA.isLt; omega), hszA]
  have hnaNe0 : msA.setWidth 64 ≠ 0#64 := fun hz => by
    have := congrArg BitVec.toNat hz; rw [hna64] at this; change lsA.length = 0 at this; omega
  have hna1ToNat : (msA.setWidth 64 + 1#64).toNat = lsA.length + 1 := by
    rw [BitVec.toNat_add, hna64, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
  have hshl3 : ((msA.setWidth 64 + 1#64) <<< (3 : BitVec 64)).toNat = (lsA.length + 1) * 8 := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hna1ToNat,
      show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
      show (2 : Nat) ^ 3 = 8 from rfl,
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
  have hnotSmallSum : ¬ aVal + v.toNat ≤ lkMaxSmallNat := by omega
  have closeA : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
      (LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆ cell (t := i32) (a + 8#64) maA ⋆
       cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆
       region (a + 24#64) (eA.cap - 24) ⋆ array64 mdA lsA ⋆
       region (mdA + BitVec.ofNat 64 (lsA.length * 8)) (lcA - lsA.length * 8) ⋆ G) m' →
      (LkNatMem a aVal ⋆ G) m' := by
    intro G m' hm'
    refine lkNatMem_of_mpz hgtA haSc hpayA hwfA hmdA hlenMaxA hposA htopA hvalA ?_
    unfold LkHeapObj.atPtr; rw [hpayA]; unfold LkObjPayload.atPtr
    simp only [hmdA, ↓reduceIte]; framecalc using hm'
  unfold LkHeapObj.atPtr at hmA; rw [hpayA] at hmA
  unfold LkObjPayload.atPtr at hmA; simp only [hmdA, ↓reduceIte] at hmA
  sym =>
    fsteps_nogrp
    · ftactic =>
        exfalso; have : (0x0FFFFFFF : Nat) ≤ (msA.setWidth 64).toNat := by c0_grind
        rw [hna64] at this; unfold lkMaxMpzLimbs at hlenMaxA; omega
    · ftactic =>
        refine wp_call_spec hMalloc ?_
        dsimp only [vals, Arg.val]
        refine ⟨regs, live,
          lkRtMetaMem rt rm ⋆ LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆
          cell (t := i32) (a + 8#64) maA ⋆ cell (t := i32) (a + 12#64) msA ⋆
          cell64 (a + 16#64) mdA ⋆ region (a + 24#64) (eA.cap - 24) ⋆
          array64 mdA lsA ⋆
          region (mdA + BitVec.ofNat 64 (lsA.length * 8)) (lcA - lsA.length * 8) ⋆ R,
          by framecalc using hmA, ?_⟩
        rintro lp m1 (⟨rfl, _, hm1⟩ |
          ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
        · sym =>
            fsteps
            ftactic =>
              unfold LkNatOut; simp only [hnotSmallSum, ↓reduceIte]
              have hm1' := closeA (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)
                (sep_cast hm1 (by ac_rfl))
              exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, sep_cast hm1' (by ac_rfl)⟩
        · change ((msA.setWidth 64 + 1#64) <<< (3 : BitVec 64)).toNat ≤ lcap at hlcapGe
          rw [hshl3] at hlcapGe
          have hlcapLe : lcap ≤ 2 ^ 64 := by omega
          obtain ⟨Rest, hRestEq⟩ : ∃ Rest : Mem 64 → Prop, Rest =
              (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆
               LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆ cell (t := i32) (a + 8#64) maA ⋆
               cell (t := i32) (a + 12#64) msA ⋆ region (a + 24#64) (eA.cap - 24) ⋆
               region (mdA + BitVec.ofNat 64 (lsA.length * 8)) (lcA - lsA.length * 8) ⋆ R) :=
            ⟨_, rfl⟩
          have hm1r : (region lp lcap ⋆ (cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ Rest)) m1 := by
            rw [hRestEq]; framecalc using hm1
          clear hm1 hmA
          obtain ⟨dstXs, hdstLen, hm1a⟩ :=
            region_split_array64 (p := lp) (n := lsA.length + 1) (cap := lcap)
              (R := cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ Rest) hlcapGe hlcapLe hm1r
          clear hm1r
          obtain ⟨Frame, hFrameEq⟩ : ∃ Frame : Mem 64 → Prop, Frame =
              (array64 mdA lsA ⋆
               (region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                  (lcap - (lsA.length + 1) * 8) ⋆
                cell64 (a + 16#64) mdA ⋆ Rest)) := ⟨_, rfl⟩
          have h0LtDst : 0 < dstXs.length := by omega
          sym =>
            fsteps_nogrp
            ftactic =>
              rename_i m2 pk0 hpk0 hpk0Len hm2
              change wp _ _ _ (.group _ _) _
              let s0 := (lsA[0]'hposA) + v + BitVec.ofNat 64 false.toNat
              let c0 := decide (2 ^ 64 ≤ (lsA[0]'hposA).toNat + v.toNat + false.toNat)
              refine wp_while_record (ts := [.bool, i64])
                (α := Bool × BitVec 64 × List (BitVec 64))
                (fun st => (st.1, st.2.1, ()))
                (fun st => lsA.length - st.2.1.toNat)
                (fun st => 1 ≤ st.2.1.toNat ∧ st.2.1.toNat ≤ lsA.length ∧
                  st.2.2.length = lsA.length + 1 ∧
                  limbsVal (st.2.2.take st.2.1.toNat) +
                    (if st.1 then 1 else 0) * 2 ^ (64 * st.2.1.toNat) =
                    limbsVal (lsA.take st.2.1.toNat) + v.toNat)
                (fun st => array64 lp st.2.2)
                Frame
                (fun _L hL => by
                  refine hL (c0, 1#64, pk0) m2
                    ⟨Nat.le_refl 1, hposA, by rw [hpk0Len, hdstLen], ?_⟩
                    (by rw [hFrameEq]; framecalc using hm2)
                  rw [hpk0]
                  change limbsVal ((dstXs.set 0 s0).take 1) + (if c0 then 1 else 0) * 2 ^ (64 * 1) =
                    limbsVal (lsA.take 1) + v.toNat
                  rw [limbsVal_take_set_succ dstXs s0 (by omega), limbsVal_take_succ hposA,
                    limbsVal_take_zero]
                  have hstep := addc_limbs_step (outP := 0) (aP := 0) (bP := 0)
                    (carry := false) (i := 0) (by simp) (addc_toNat (lsA[0]'hposA) v false)
                  simpa [s0, c0] using hstep)
                fun _L ⟨c, i, curXs⟩ mL ⟨hiGe1, hiLe, hcurLen, hsumInv⟩ hmL ih => ?_
              clear hm1a hm2
              dsimp only [Blocks.get] at hiGe1 hiLe hcurLen hsumInv hmL ⊢
              have hfitA : (lsA.length + 1) * 8 < 2 ^ 64 := by
                unfold lkMaxMpzLimbs at hlenMaxA; omega
              by_cases hilt : i.toNat < lsA.length
              · have hult : i.ult (msA.setWidth 64) = true := by
                  unfold BitVec.ult; rw [hna64]; simp [hilt]
                have hi8 : (i * 8#64).toNat / 8 = i.toNat := by
                  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                    Nat.mod_eq_of_lt (by omega), Nat.mul_div_left _ (by decide)]
                have hiLtCur : (i * 8#64).toNat / 8 < curXs.length := by omega
                have hiLtA : (i * 8#64).toNat / 8 < lsA.length := by omega
                have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                rw [hFrameEq] at hmL
                sym =>
                  fsteps
                  ftactic =>
                    rename_i mL' pki hpki hpkiLen hmL'
                    let va := lsA[i.toNat]'hilt
                    let si := va + 0#64 + BitVec.ofNat 64 c.toNat
                    let ci := decide (2 ^ 64 ≤ va.toNat + (0#64 : BitVec 64).toNat + c.toNat)
                    refine ih (ci, i + 1#64, pki) mL' (by dsimp only; rw [hi1]; omega)
                      ⟨by dsimp only; rw [hi1]; omega, by dsimp only; rw [hi1]; omega,
                       by dsimp only; rw [hpkiLen, hcurLen], ?_⟩
                      (by rw [hFrameEq]; framecalc using hmL')
                    dsimp only; rw [hpki, hi1]
                    change limbsVal ((curXs.set i.toNat si).take (i.toNat + 1)) +
                        (if ci then 1 else 0) * 2 ^ (64 * (i.toNat + 1)) =
                      limbsVal (lsA.take (i.toNat + 1)) + v.toNat
                    rw [limbsVal_take_set_succ curXs si (by omega), limbsVal_take_succ hilt]
                    simpa [si, ci] using addc_limbs_step hsumInv (addc_toNat va 0#64 c)
              · have hult : i.ult (msA.setWidth 64) = false := by
                  unfold BitVec.ult; rw [hna64]; simp [hilt]
                have hiEq : i.toNat = lsA.length := by omega
                have hna8 : (msA.setWidth 64 * 8#64).toNat / 8 = lsA.length := by
                  rw [BitVec.toNat_mul, hna64, show (8#64 : BitVec 64).toNat = 8 from rfl,
                    Nat.mod_eq_of_lt (by omega), Nat.mul_div_left _ (by decide)]
                have hnaLtCur : (msA.setWidth 64 * 8#64).toNat / 8 < curXs.length := by omega
                rw [hFrameEq] at hmL
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    rename_i mE pkEnd hpkEnd hpkEndLen hmE
                    refine wp_call_spec hFinish ?_
                    dsimp only [vals, Arg.val]
                    have hlenEnd : pkEnd.length = lsA.length + 1 := hpkEndLen.trans hcurLen
                    have hvalFinal : limbsVal pkEnd = aVal + v.toNat := by
                      rw [hpkEnd]
                      change limbsVal (curXs.set msA.toNat (BitVec.ofNat 64 c.toNat)) = _
                      rw [hszA]
                      exact limbsVal_set_top hcurLen
                        (by simpa only [hiEq, List.take_length, hvalA] using hsumInv)
                    have hmEA : (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                        lkRtMetaMem rt rm ⋆ array64 lp pkEnd ⋆
                        region (lp + BitVec.ofNat 64 (pkEnd.length * 8))
                          (lcap - pkEnd.length * 8) ⋆ (LkNatMem a aVal ⋆ R)) mE := by
                      rw [hRestEq] at hmE
                      have h1 := closeA (m' := mE)
                        (G := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                          lkRtMetaMem rt rm ⋆ array64 lp pkEnd ⋆
                          region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                            (lcap - (lsA.length + 1) * 8) ⋆ R) (by framecalc using hmE)
                      rw [hlenEnd]; framecalc using h1
                    refine ⟨regs, regs1, live, rm, pkEnd, lcap, aVal + v.toNat,
                      LkNatMem a aVal ⋆ R, hgeom1, hlpNe, hlpMod, hlpNone,
                      by change (msA.setWidth 64 + 1#64).toNat = pkEnd.length
                         rw [hna1ToNat, hlenEnd],
                      by rw [hlenEnd]; exact hlenMaxA,
                      by rw [hlenEnd]; exact hlcapGe, hlcapLe, hvalFinal, hmEA, ?_⟩
                    intro p m' hout; dsimp only [wp]; exact hQ p m' hout

private theorem lk_mpz_add_mpz_disj_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec)
    (rt a b : BitVec 64) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
    (aVal bVal : Nat) (R : Mem 64 → Prop)
    (hgtA : lkMaxSmallNat < aVal) (hgtB : lkMaxSmallNat < bVal)
    (hleLimbs : limbLenNat bVal ≤ limbLenNat aVal)
    (hDisj : ((LkNatMem a aVal ⋆ LkNatMem b bVal) ⋆
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
    (hQ : ∀ p m',
      LkNatOut rt regs live rm (aVal + bVal) p (LkNatPairMem a b aVal bVal ⋆ R) m' →
      Q (p, ()) m') :
    Func.wp Γ lk_mpz_add_mpz.body (rt, a, b, ()) m Q X := by
  dsimp only [Func.wp, lk_mpz_add_mpz, lk_mpz_add_mpz_body]
  have hnotSmallSum : ¬ aVal + bVal ≤ lkMaxSmallNat := by omega
  obtain ⟨eA, maA, msA, mdA, lsA, lcA, haSc, hpayA, hwfA, hmdA, hlenMaxA, hposA, htopA,
    hvalA, hmA⟩ := lkNatMem_mpz_props hgtA (sep_cast hDisj (by ac_rfl) :
      (LkNatMem a aVal ⋆ (LkNatMem b bVal ⋆ MultiHeapInv rt regs live ⋆
        lkRtMetaMem rt rm ⋆ R)) m)
  obtain ⟨eB, maB, msB, mdB, lsB, lcB, hbSc, hpayB, hwfB, hmdB, hlenMaxB, hposB, htopB,
    hvalB, hmAB⟩ := lkNatMem_mpz_props hgtB (sep_cast hmA (by ac_rfl) :
      (LkNatMem b bVal ⋆ (eA.atPtr a ⋆ MultiHeapInv rt regs live ⋆
        lkRtMetaMem rt rm ⋆ R)) m)
  have hszA : msA.toNat = lsA.length := by rw [hpayA] at hwfA; exact (hwfA.2.2.2.2 hmdA).1
  have hszB : msB.toNat = lsB.length := by rw [hpayB] at hwfB; exact (hwfB.2.2.2.2 hmdB).1
  have hlenLe : lsB.length ≤ lsA.length := by
    have h1 := limbLenNat_eq_of_nonzero_last hposA htopA
    have h2 := limbLenNat_eq_of_nonzero_last hposB htopB
    rw [hvalA] at h1; rw [hvalB] at h2; omega
  have hna64 : (msA.setWidth 64).toNat = lsA.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msA.isLt; omega), hszA]
  have hnb64 : (msB.setWidth 64).toNat = lsB.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msB.isLt; omega), hszB]
  have hnbNe0 : msB.setWidth 64 ≠ 0#64 := fun hz => by
    have := congrArg BitVec.toNat hz; rw [hnb64] at this; change lsB.length = 0 at this; omega
  have hna1ToNat : (msA.setWidth 64 + 1#64).toNat = lsA.length + 1 := by
    rw [BitVec.toNat_add, hna64, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
  have hshl3 : ((msA.setWidth 64 + 1#64) <<< (3 : BitVec 64)).toNat = (lsA.length + 1) * 8 := by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hna1ToNat,
      show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
      show (2 : Nat) ^ 3 = 8 from rfl,
      Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
  have closeDisj : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
      (LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆ cell (t := i32) (a + 8#64) maA ⋆
       cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆
       region (a + 24#64) (eA.cap - 24) ⋆ array64 mdA lsA ⋆
       region (mdA + BitVec.ofNat 64 (lsA.length * 8)) (lcA - lsA.length * 8) ⋆
       LeanObjHdr.bytesRep.atPtr b eB.hdr ⋆ cell (t := i32) (b + 8#64) maB ⋆
       cell (t := i32) (b + 12#64) msB ⋆ cell64 (b + 16#64) mdB ⋆
       region (b + 24#64) (eB.cap - 24) ⋆ array64 mdB lsB ⋆
       region (mdB + BitVec.ofNat 64 (lsB.length * 8)) (lcB - lsB.length * 8) ⋆ G) m' →
      (LkNatPairMem a b aVal bVal ⋆ G) m' := by
    intro G m' hm'
    have hA : (eA.atPtr a ⋆ (eB.atPtr b ⋆ G)) m' := by
      unfold LkHeapObj.atPtr; rw [hpayA, hpayB]; unfold LkObjPayload.atPtr
      simp only [hmdA, hmdB, ↓reduceIte]; framecalc using hm'
    have h1 := lkNatMem_of_mpz (R := eB.atPtr b ⋆ G) hgtA haSc hpayA hwfA hmdA hlenMaxA
      hposA htopA hvalA hA
    have h2 := lkNatMem_of_mpz (R := LkNatMem a aVal ⋆ G) hgtB hbSc hpayB hwfB hmdB hlenMaxB
      hposB htopB hvalB (sep_cast h1 (by ac_rfl))
    exact sep_mono (fun _ h => Or.inr h) (sep_cast h2 (by ac_rfl))
  clear hDisj hmA
  unfold LkHeapObj.atPtr at hmAB; rw [hpayA, hpayB] at hmAB
  unfold LkObjPayload.atPtr at hmAB; simp only [hmdA, hmdB, ↓reduceIte] at hmAB
  sym =>
    fsteps_nogrp
    · ftactic =>
        exfalso; have : (0x0FFFFFFF : Nat) ≤ (msA.setWidth 64).toNat := by c0_grind
        rw [hna64] at this; unfold lkMaxMpzLimbs at hlenMaxA; omega
    · ftactic =>
        refine wp_call_spec hMalloc ?_
        dsimp only [vals, Arg.val]
        refine ⟨regs, live,
          lkRtMetaMem rt rm ⋆
          LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆ cell (t := i32) (a + 8#64) maA ⋆
          cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆
          region (a + 24#64) (eA.cap - 24) ⋆ array64 mdA lsA ⋆
          region (mdA + BitVec.ofNat 64 (lsA.length * 8)) (lcA - lsA.length * 8) ⋆
          LeanObjHdr.bytesRep.atPtr b eB.hdr ⋆ cell (t := i32) (b + 8#64) maB ⋆
          cell (t := i32) (b + 12#64) msB ⋆ cell64 (b + 16#64) mdB ⋆
          region (b + 24#64) (eB.cap - 24) ⋆ array64 mdB lsB ⋆
          region (mdB + BitVec.ofNat 64 (lsB.length * 8)) (lcB - lsB.length * 8) ⋆ R,
          by framecalc using hmAB, ?_⟩
        rintro lp m1 (⟨rfl, _, hm1⟩ |
          ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
        · sym =>
            fsteps
            ftactic =>
              unfold LkNatOut; simp only [hnotSmallSum, ↓reduceIte]
              have hm1' := closeDisj (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)
                (sep_cast hm1 (by ac_rfl))
              exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, sep_cast hm1' (by ac_rfl)⟩
        · change ((msA.setWidth 64 + 1#64) <<< (3 : BitVec 64)).toNat ≤ lcap at hlcapGe
          rw [hshl3] at hlcapGe
          have hlcapLe : lcap ≤ 2 ^ 64 := by omega
          obtain ⟨Rest, hRestEq⟩ : ∃ Rest : Mem 64 → Prop, Rest =
              (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆
               LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆ cell (t := i32) (a + 8#64) maA ⋆
               cell (t := i32) (a + 12#64) msA ⋆ region (a + 24#64) (eA.cap - 24) ⋆
               region (mdA + BitVec.ofNat 64 (lsA.length * 8)) (lcA - lsA.length * 8) ⋆
               LeanObjHdr.bytesRep.atPtr b eB.hdr ⋆ cell (t := i32) (b + 8#64) maB ⋆
               cell (t := i32) (b + 12#64) msB ⋆ region (b + 24#64) (eB.cap - 24) ⋆
               region (mdB + BitVec.ofNat 64 (lsB.length * 8)) (lcB - lsB.length * 8) ⋆ R) :=
            ⟨_, rfl⟩
          have hm1r : (region lp lcap ⋆ (cell64 (a + 16#64) mdA ⋆ cell64 (b + 16#64) mdB ⋆
              array64 mdA lsA ⋆ array64 mdB lsB ⋆ Rest)) m1 := by
            rw [hRestEq]; framecalc using hm1
          clear hm1 hmAB
          obtain ⟨dstXs, hdstLen, hm1a⟩ :=
            region_split_array64 (p := lp) (n := lsA.length + 1) (cap := lcap)
              (R := cell64 (a + 16#64) mdA ⋆ cell64 (b + 16#64) mdB ⋆
                array64 mdA lsA ⋆ array64 mdB lsB ⋆ Rest) hlcapGe hlcapLe hm1r
          clear hm1r
          obtain ⟨Frame, hFrameEq⟩ : ∃ Frame : Mem 64 → Prop, Frame =
              (array64 mdA lsA ⋆ array64 mdB lsB ⋆
               (region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                  (lcap - (lsA.length + 1) * 8) ⋆
                cell64 (a + 16#64) mdA ⋆ cell64 (b + 16#64) mdB ⋆ Rest)) := ⟨_, rfl⟩
          have hfitA : (lsA.length + 1) * 8 < 2 ^ 64 := by
            unfold lkMaxMpzLimbs at hlenMaxA; omega
          sym =>
            fsteps_nogrp
            ftactic =>
              change wp _ _ _ (.group _ _) _
              refine wp_while_record (ts := [.bool, i64])
                (α := Bool × BitVec 64 × List (BitVec 64))
                (fun st => (st.1, st.2.1, ()))
                (fun st => lsB.length - st.2.1.toNat)
                (fun st => st.2.1.toNat ≤ lsB.length ∧ st.2.2.length = lsA.length + 1 ∧
                  limbsVal (st.2.2.take st.2.1.toNat) +
                    (if st.1 then 1 else 0) * 2 ^ (64 * st.2.1.toNat) =
                    limbsVal (lsA.take st.2.1.toNat) + limbsVal (lsB.take st.2.1.toNat))
                (fun st => array64 lp st.2.2)
                Frame
                (fun _L hL => hL (false, 0#64, dstXs) m1 ⟨Nat.zero_le _, hdstLen, by simp⟩
                  (by rw [hFrameEq]; framecalc using hm1a))
                fun _L ⟨c, i, curXs⟩ mL ⟨hiLe, hcurLen, hsumInv⟩ hmL ih => ?_
              clear hm1a
              dsimp only [Blocks.get] at hiLe hcurLen hsumInv hmL ⊢
              by_cases hilt : i.toNat < lsB.length
              · have hult : i.ult (msB.setWidth 64) = true := by
                  unfold BitVec.ult; rw [hnb64]; simp [hilt]
                have hi8 : (i * 8#64).toNat / 8 = i.toNat := by
                  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                    Nat.mod_eq_of_lt (by omega), Nat.mul_div_left _ (by decide)]
                have hiLtCur : (i * 8#64).toNat / 8 < curXs.length := by omega
                have hiLtA : (i * 8#64).toNat / 8 < lsA.length := by omega
                have hiLtB : (i * 8#64).toNat / 8 < lsB.length := by omega
                have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                rw [hFrameEq] at hmL
                sym =>
                  fsteps
                  ftactic =>
                    rename_i mL' pki hpki hpkiLen hmL'
                    let va := lsA[i.toNat]'(by omega)
                    let vb := lsB[i.toNat]'hilt
                    let si := va + vb + BitVec.ofNat 64 c.toNat
                    let ci := decide (2 ^ 64 ≤ va.toNat + vb.toNat + c.toNat)
                    refine ih (ci, i + 1#64, pki) mL' (by dsimp only; rw [hi1]; omega)
                      ⟨by dsimp only; rw [hi1]; omega, by dsimp only; rw [hpkiLen, hcurLen], ?_⟩
                      (by rw [hFrameEq]; framecalc using hmL')
                    dsimp only; rw [hpki, hi1]
                    change limbsVal ((curXs.set i.toNat si).take (i.toNat + 1)) +
                        (if ci then 1 else 0) * 2 ^ (64 * (i.toNat + 1)) =
                      limbsVal (lsA.take (i.toNat + 1)) + limbsVal (lsB.take (i.toNat + 1))
                    rw [limbsVal_take_set_succ curXs si (by omega),
                      limbsVal_take_succ (by omega : i.toNat < lsA.length),
                      limbsVal_take_succ hilt]
                    simpa [si, ci] using addc_limbs_step hsumInv (addc_toNat va vb c)
              · have hult : i.ult (msB.setWidth 64) = false := by
                  unfold BitVec.ult; rw [hnb64]; simp [hilt]
                have hiEqB : i.toNat = lsB.length := Nat.le_antisymm hiLe (Nat.le_of_not_lt hilt)
                rw [hiEqB, List.take_length, hvalB] at hsumInv
                clear ih
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    change wp _ _ _ (.group _ _) _
                    refine wp_while_record (ts := [.bool, i64])
                      (α := Bool × BitVec 64 × List (BitVec 64))
                      (fun st => (st.1, st.2.1, ()))
                      (fun st => lsA.length - st.2.1.toNat)
                      (fun st => st.2.1.toNat ≤ lsA.length ∧ st.2.2.length = lsA.length + 1 ∧
                        limbsVal (st.2.2.take st.2.1.toNat) +
                          (if st.1 then 1 else 0) * 2 ^ (64 * st.2.1.toNat) =
                          limbsVal (lsA.take st.2.1.toNat) + bVal)
                      (fun st => array64 lp st.2.2)
                      Frame
                      (fun _L2 hL2 => hL2 (c, i, curXs) mL
                        ⟨hiEqB ▸ hlenLe, hcurLen, by rwa [hiEqB]⟩ hmL)
                      fun _L2 ⟨c2, i2, curXs2⟩ mL2 ⟨hi2Le, hcur2Len, hsum2Inv⟩ hmL2 ih2 => ?_
                    clear hmL hsumInv
                    dsimp only [Blocks.get] at hi2Le hcur2Len hsum2Inv hmL2 ⊢
                    by_cases hi2lt : i2.toNat < lsA.length
                    · have hult2 : i2.ult (msA.setWidth 64) = true := by
                        unfold BitVec.ult; rw [hna64]; simp [hi2lt]
                      have hi2Lt8 : i2.toNat * 8 < 2 ^ 64 :=
                        Nat.lt_trans (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_lt hi2lt)
                          (by decide)) hfitA
                      have hi2_8 : (i2 * 8#64).toNat / 8 = i2.toNat := by
                        rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                          Nat.mod_eq_of_lt hi2Lt8, Nat.mul_div_left _ (by decide)]
                      have hi2LtCur : (i2 * 8#64).toNat / 8 < curXs2.length := by
                        rw [hi2_8, hcur2Len]; exact Nat.lt_succ_of_lt hi2lt
                      have hi2LtA : (i2 * 8#64).toNat / 8 < lsA.length := by
                        rw [hi2_8]; exact hi2lt
                      have hi2_1 : (i2 + 1#64).toNat = i2.toNat + 1 := by
                        have hlt1 : i2.toNat + 1 < 2 ^ 64 :=
                          Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi2lt)
                            (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ _)
                              (Nat.le_mul_of_pos_right _ (by decide))) hfitA)
                        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                          Nat.mod_eq_of_lt hlt1]
                      rw [hFrameEq] at hmL2
                      sym =>
                        fsteps
                        ftactic =>
                          rename_i mL2' pki2 hpki2 hpki2Len hmL2'
                          let va2 := lsA[i2.toNat]'hi2lt
                          let si2 := va2 + 0#64 + BitVec.ofNat 64 c2.toNat
                          let ci2 := decide (2 ^ 64 ≤ va2.toNat + (0#64 : BitVec 64).toNat +
                            c2.toNat)
                          refine ih2 (ci2, i2 + 1#64, pki2) mL2'
                            (by dsimp only; rw [hi2_1]
                                exact Nat.sub_lt_sub_left hi2lt (Nat.lt_succ_self _))
                            ⟨by dsimp only; rw [hi2_1]; exact Nat.succ_le_of_lt hi2lt,
                             by dsimp only; rw [hpki2Len, hcur2Len], ?_⟩
                            (by rw [hFrameEq]; framecalc using hmL2')
                          dsimp only; rw [hpki2, hi2_1]
                          change limbsVal ((curXs2.set i2.toNat si2).take (i2.toNat + 1)) +
                              (if ci2 then 1 else 0) * 2 ^ (64 * (i2.toNat + 1)) =
                            limbsVal (lsA.take (i2.toNat + 1)) + bVal
                          rw [limbsVal_take_set_succ curXs2 si2
                              (by rw [hcur2Len]; exact Nat.lt_succ_of_lt hi2lt),
                            limbsVal_take_succ hi2lt]
                          simpa [si2, ci2] using addc_limbs_step hsum2Inv (addc_toNat va2 0#64 c2)
                    · have hult2 : i2.ult (msA.setWidth 64) = false := by
                        unfold BitVec.ult; rw [hna64]; simp [hi2lt]
                      have hi2EqA : i2.toNat = lsA.length :=
                        Nat.le_antisymm hi2Le (Nat.le_of_not_lt hi2lt)
                      have hnaLt8 : lsA.length * 8 < 2 ^ 64 :=
                        Nat.lt_trans (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _)
                          (by decide)) hfitA
                      have hna8 : (msA.setWidth 64 * 8#64).toNat / 8 = lsA.length := by
                        rw [BitVec.toNat_mul, hna64, show (8#64 : BitVec 64).toNat = 8 from rfl,
                          Nat.mod_eq_of_lt hnaLt8, Nat.mul_div_left _ (by decide)]
                      have hnaLtCur2 : (msA.setWidth 64 * 8#64).toNat / 8 < curXs2.length := by
                        rw [hna8, hcur2Len]; exact Nat.lt_succ_self _
                      clear ih2
                      rw [hFrameEq] at hmL2
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i mE pkEnd hpkEnd hpkEndLen hmE
                          clear hmL2
                          refine wp_call_spec hFinish ?_
                          dsimp only [vals, Arg.val]
                          have hlenEnd : pkEnd.length = lsA.length + 1 :=
                            hpkEndLen.trans hcur2Len
                          have hvalFinal : limbsVal pkEnd = aVal + bVal := by
                            rw [hpkEnd]
                            change limbsVal (curXs2.set msA.toNat (BitVec.ofNat 64 c2.toNat)) = _
                            rw [hszA]
                            exact limbsVal_set_top hcur2Len
                              (by simpa only [hi2EqA, List.take_length, hvalA] using hsum2Inv)
                          have hmEP : (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                              lkRtMetaMem rt rm ⋆ array64 lp pkEnd ⋆
                              region (lp + BitVec.ofNat 64 (pkEnd.length * 8))
                                (lcap - pkEnd.length * 8) ⋆
                              (LkNatPairMem a b aVal bVal ⋆ R)) mE := by
                            rw [hRestEq] at hmE
                            have h1 := closeDisj (m' := mE)
                              (G := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                                lkRtMetaMem rt rm ⋆ array64 lp pkEnd ⋆
                                region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                                  (lcap - (lsA.length + 1) * 8) ⋆ R) (by framecalc using hmE)
                            rw [hlenEnd]; framecalc using h1
                          refine ⟨regs, regs1, live, rm, pkEnd, lcap, aVal + bVal,
                            LkNatPairMem a b aVal bVal ⋆ R, hgeom1, hlpNe, hlpMod, hlpNone,
                            by change (msA.setWidth 64 + 1#64).toNat = pkEnd.length
                               rw [hna1ToNat, hlenEnd],
                            by rw [hlenEnd]; exact hlenMaxA,
                            by rw [hlenEnd]; exact hlcapGe, hlcapLe, hvalFinal, hmEP, ?_⟩
                          intro p m' hout; dsimp only [wp]; exact hQ p m' hout

theorem lk_mpz_add_mpz_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec) :
    ∀ xs m Q X, lkMpzAddMpzSpec xs m Q X → Func.wp Γ lk_mpz_add_mpz.body xs m Q X := by
  rintro ⟨rt, a, b, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, bVal, R, hgtA, hgtB, hleLimbs, hm, hQ⟩
  dsimp only [Func.wp, lk_mpz_add_mpz, lk_mpz_add_mpz_body]
  have hnotSmallSum : ¬ aVal + bVal ≤ lkMaxSmallNat := by omega
  rcases sep_or_l.mp (sep_cast hm (by ac_rfl) :
    (LkNatPairMem a b aVal bVal ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m)
    with hAlias | hDisj
  · rw [sep_pure_l, sep_pure_l] at hAlias
    obtain ⟨hab, hveq, hmA0⟩ := hAlias
    subst hab; subst hveq
    obtain ⟨eA, maA, msA, mdA, lsA, lcA, haSc, hpayA, hwfA, hmdA, hlenMaxA, hposA, htopA,
      hvalA, hmA⟩ := lkNatMem_mpz_props hgtA hmA0
    have hszA : msA.toNat = lsA.length := by rw [hpayA] at hwfA; exact (hwfA.2.2.2.2 hmdA).1
    have hna64 : (msA.setWidth 64).toNat = lsA.length := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := msA.isLt; omega), hszA]
    have hnaNe0 : msA.setWidth 64 ≠ 0#64 := fun hz => by
      have := congrArg BitVec.toNat hz; rw [hna64] at this; change lsA.length = 0 at this; omega
    have hna1ToNat : (msA.setWidth 64 + 1#64).toNat = lsA.length + 1 := by
      rw [BitVec.toNat_add, hna64, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
    have hshl3 : ((msA.setWidth 64 + 1#64) <<< (3 : BitVec 64)).toNat = (lsA.length + 1) * 8 := by
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hna1ToNat,
        show ((3 : BitVec 64)).toNat = 3 from rfl, Nat.shiftLeft_eq,
        show (2 : Nat) ^ 3 = 8 from rfl,
        Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
    have closeAlias : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
        (LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆ cell (t := i32) (a + 8#64) maA ⋆
         cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆
         region (a + 24#64) (eA.cap - 24) ⋆ array64 mdA lsA ⋆
         region (mdA + BitVec.ofNat 64 (lsA.length * 8)) (lcA - lsA.length * 8) ⋆ G) m' →
        (LkNatPairMem a a aVal aVal ⋆ G) m' := by
      intro G m' hm'
      refine sep_mono (fun _ h => Or.inl ⟨rfl, rfl, h⟩)
        (lkNatMem_of_mpz hgtA haSc hpayA hwfA hmdA hlenMaxA hposA htopA hvalA ?_)
      unfold LkHeapObj.atPtr; rw [hpayA]; unfold LkObjPayload.atPtr
      simp only [hmdA, ↓reduceIte]; framecalc using hm'
    unfold LkHeapObj.atPtr at hmA; rw [hpayA] at hmA
    unfold LkObjPayload.atPtr at hmA; simp only [hmdA, ↓reduceIte] at hmA
    sym =>
      fsteps_nogrp
      · ftactic =>
          exfalso; have : (0x0FFFFFFF : Nat) ≤ (msA.setWidth 64).toNat := by c0_grind
          rw [hna64] at this; unfold lkMaxMpzLimbs at hlenMaxA; omega
      · ftactic =>
          refine wp_call_spec hMalloc ?_
          dsimp only [vals, Arg.val]
          refine ⟨regs, live,
            lkRtMetaMem rt rm ⋆ LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆
            cell (t := i32) (a + 8#64) maA ⋆ cell (t := i32) (a + 12#64) msA ⋆
            cell64 (a + 16#64) mdA ⋆ region (a + 24#64) (eA.cap - 24) ⋆
            array64 mdA lsA ⋆
            region (mdA + BitVec.ofNat 64 (lsA.length * 8)) (lcA - lsA.length * 8) ⋆ R,
            by framecalc using hmA, ?_⟩
          rintro lp m1 (⟨rfl, _, hm1⟩ |
            ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
          · sym =>
              fsteps
              ftactic =>
                unfold LkNatOut; simp only [hnotSmallSum, ↓reduceIte]
                have hm1' := closeAlias (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)
                  (sep_cast hm1 (by ac_rfl))
                exact Or.inl ⟨rfl, regs, sameRegionsGeom_refl regs, sep_cast hm1' (by ac_rfl)⟩
          · change ((msA.setWidth 64 + 1#64) <<< (3 : BitVec 64)).toNat ≤ lcap at hlcapGe
            rw [hshl3] at hlcapGe
            have hlcapLe : lcap ≤ 2 ^ 64 := by omega
            obtain ⟨Rest, hRestEq⟩ : ∃ Rest : Mem 64 → Prop, Rest =
                (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆ lkRtMetaMem rt rm ⋆
                 LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆ cell (t := i32) (a + 8#64) maA ⋆
                 cell (t := i32) (a + 12#64) msA ⋆ region (a + 24#64) (eA.cap - 24) ⋆
                 region (mdA + BitVec.ofNat 64 (lsA.length * 8)) (lcA - lsA.length * 8) ⋆ R) :=
              ⟨_, rfl⟩
            have hm1r : (region lp lcap ⋆ (cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ Rest)) m1 :=
              by rw [hRestEq]; framecalc using hm1
            clear hm1 hmA
            obtain ⟨dstXs, hdstLen, hm1a⟩ :=
              region_split_array64 (p := lp) (n := lsA.length + 1) (cap := lcap)
                (R := cell64 (a + 16#64) mdA ⋆ array64 mdA lsA ⋆ Rest) hlcapGe hlcapLe hm1r
            clear hm1r
            obtain ⟨Frame, hFrameEq⟩ : ∃ Frame : Mem 64 → Prop, Frame =
                (array64 mdA lsA ⋆
                 (region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                    (lcap - (lsA.length + 1) * 8) ⋆
                  cell64 (a + 16#64) mdA ⋆ Rest)) := ⟨_, rfl⟩
            sym =>
              fsteps_nogrp
              ftactic =>
                change wp _ _ _ (.group _ _) _
                refine wp_while_record (ts := [.bool, i64])
                  (α := Bool × BitVec 64 × List (BitVec 64))
                  (fun st => (st.1, st.2.1, ()))
                  (fun st => lsA.length - st.2.1.toNat)
                  (fun st => st.2.1.toNat ≤ lsA.length ∧ st.2.2.length = lsA.length + 1 ∧
                    limbsVal (st.2.2.take st.2.1.toNat) +
                      (if st.1 then 1 else 0) * 2 ^ (64 * st.2.1.toNat) =
                      limbsVal (lsA.take st.2.1.toNat) + limbsVal (lsA.take st.2.1.toNat))
                  (fun st => array64 lp st.2.2)
                  Frame
                  (fun _L hL => hL (false, 0#64, dstXs) m1 ⟨Nat.zero_le _, hdstLen, by simp⟩
                    (by rw [hFrameEq]; framecalc using hm1a))
                  fun _L ⟨c, i, curXs⟩ mL ⟨hiLe, hcurLen, hsumInv⟩ hmL ih => ?_
                clear hm1a
                dsimp only [Blocks.get] at hiLe hcurLen hsumInv hmL ⊢
                have hfitA : (lsA.length + 1) * 8 < 2 ^ 64 := by
                  unfold lkMaxMpzLimbs at hlenMaxA; omega
                by_cases hilt : i.toNat < lsA.length
                · have hult : i.ult (msA.setWidth 64) = true := by
                    unfold BitVec.ult; rw [hna64]; simp [hilt]
                  have hi8 : (i * 8#64).toNat / 8 = i.toNat := by
                    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
                      Nat.mod_eq_of_lt (by omega), Nat.mul_div_left _ (by decide)]
                  have hiLtCur : (i * 8#64).toNat / 8 < curXs.length := by omega
                  have hiLtA : (i * 8#64).toNat / 8 < lsA.length := by omega
                  have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  rw [hFrameEq] at hmL
                  sym =>
                    fsteps
                    ftactic =>
                      rename_i mL' pki hpki hpkiLen hmL'
                      let va := lsA[i.toNat]'hilt
                      let si := va + va + BitVec.ofNat 64 c.toNat
                      let ci := decide (2 ^ 64 ≤ va.toNat + va.toNat + c.toNat)
                      refine ih (ci, i + 1#64, pki) mL' (by dsimp only; rw [hi1]; omega)
                        ⟨by dsimp only; rw [hi1]; omega, by dsimp only; rw [hpkiLen, hcurLen], ?_⟩
                        (by rw [hFrameEq]; framecalc using hmL')
                      dsimp only; rw [hpki, hi1]
                      change limbsVal ((curXs.set i.toNat si).take (i.toNat + 1)) +
                          (if ci then 1 else 0) * 2 ^ (64 * (i.toNat + 1)) =
                        limbsVal (lsA.take (i.toNat + 1)) + limbsVal (lsA.take (i.toNat + 1))
                      rw [limbsVal_take_set_succ curXs si (by omega), limbsVal_take_succ hilt]
                      simpa [si, ci] using addc_limbs_step hsumInv (addc_toNat va va c)
                · have hult : i.ult (msA.setWidth 64) = false := by
                    unfold BitVec.ult; rw [hna64]; simp [hilt]
                  have hiEq : i.toNat = lsA.length := by omega
                  have hna8 : (msA.setWidth 64 * 8#64).toNat / 8 = lsA.length := by
                    rw [BitVec.toNat_mul, hna64, show (8#64 : BitVec 64).toNat = 8 from rfl,
                      Nat.mod_eq_of_lt (by omega), Nat.mul_div_left _ (by decide)]
                  have hnaLtCur : (msA.setWidth 64 * 8#64).toNat / 8 < curXs.length := by omega
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      change wp _ _ _ (.group _ _) _
                      refine wp_while_record (ts := [.bool, i64]) (α := Unit)
                        (fun _ => (c, i, ())) (fun _ => 0)
                        (fun _ => True) (fun _ => array64 lp curXs) Frame
                        (fun _L2 hL2 => hL2 () mL trivial hmL)
                        fun _L2 _ mL2 _ hmL2 _ => ?_
                      dsimp only [Blocks.get] at hmL2 ⊢
                      rw [hFrameEq] at hmL2
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rename_i mE pkEnd hpkEnd hpkEndLen hmE
                          refine wp_call_spec hFinish ?_
                          dsimp only [vals, Arg.val]
                          have hlenEnd : pkEnd.length = lsA.length + 1 := hpkEndLen.trans hcurLen
                          have hvalFinal : limbsVal pkEnd = aVal + aVal := by
                            rw [hpkEnd]
                            change limbsVal (curXs.set msA.toNat (BitVec.ofNat 64 c.toNat)) = _
                            rw [hszA]
                            exact limbsVal_set_top hcurLen
                              (by simpa only [hiEq, List.take_length, hvalA] using hsumInv)
                          have hmEA : (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                              lkRtMetaMem rt rm ⋆ array64 lp pkEnd ⋆
                              region (lp + BitVec.ofNat 64 (pkEnd.length * 8))
                                (lcap - pkEnd.length * 8) ⋆
                              (LkNatPairMem a a aVal aVal ⋆ R)) mE := by
                            rw [hRestEq] at hmE
                            have h1 := closeAlias (m' := mE)
                              (G := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                                lkRtMetaMem rt rm ⋆ array64 lp pkEnd ⋆
                                region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                                  (lcap - (lsA.length + 1) * 8) ⋆ R) (by framecalc using hmE)
                            rw [hlenEnd]; framecalc using h1
                          refine ⟨regs, regs1, live, rm, pkEnd, lcap, aVal + aVal,
                            LkNatPairMem a a aVal aVal ⋆ R, hgeom1, hlpNe, hlpMod, hlpNone,
                            by change (msA.setWidth 64 + 1#64).toNat = pkEnd.length
                               rw [hna1ToNat, hlenEnd],
                            by rw [hlenEnd]; exact hlenMaxA,
                            by rw [hlenEnd]; exact hlcapGe, hlcapLe, hvalFinal, hmEA, ?_⟩
                          intro p m' hout; dsimp only [wp]; exact hQ p m' hout
  · exact lk_mpz_add_mpz_disj_wp Γ hMalloc hFinish rt a b m Q X
      regs live rm aVal bVal R hgtA hgtB hleLimbs hDisj hQ

theorem lk_nat_succ_wp (Γ : Env)
    (hAllocU64 : Γ.Has "lk_alloc_mpz_u64" lkAllocMpzU64Spec)
    (hAddU64 : Γ.Has "lk_mpz_add_u64" lkMpzAddU64Spec) :
    ∀ xs m Q X, lkNatSuccSpec xs m Q X → Func.wp Γ lk_nat_succ.body xs m Q X := by
  rintro ⟨rt, _pool, a, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, R, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_succ, lk_nat_succ_body]
  by_cases ha : aVal ≤ lkMaxSmallNat
  · obtain ⟨_, haSc, haUnbox, _⟩ :=
      lkNatMem_scalar_props (o := a)
        (R := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) ha (sep_cast hm (by ac_rfl))
    have haOdd : (a &&& 1#64) ≠ 0#64 := bne_iff_ne.mp haSc
    have hshA : (a >>> (1 : BitVec 64)).toNat = aVal := bv64_shr1_toNat haUnbox
    sym =>
      fsteps
      · ftactic =>
          have hlt : aVal < lkMaxSmallNat := by
            have : (a >>> (1 : BitVec 64)).toNat < lkMaxSmallNat := by
              unfold lkMaxSmallNat; c0_grind
            omega
          have hadd : (a >>> (1 : BitVec 64)) + 1#64 = BitVec.ofNat 64 (aVal + 1) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, hshA, show (1#64 : BitVec 64).toNat = 1 from rfl,
              BitVec.toNat_ofNat]
          unfold LkNatOut
          simp only [show aVal + 1 ≤ lkMaxSmallNat by omega, ↓reduceIte]
          exact ⟨by change (((a >>> (1 : BitVec 64)) + 1#64) <<< (1 : BitVec 64)) ||| 1#64 = _
                    rw [hadd]; exact lkBox_eq_shl1 _,
            regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
      · ftactic =>
          have heqMax : aVal = lkMaxSmallNat := by
            have : lkMaxSmallNat ≤ (a >>> (1 : BitVec 64)).toNat := by
              unfold lkMaxSmallNat; c0_grind
            omega
          have hsuccEq : aVal + 1 = 2 ^ 63 := by rw [heqMax]; unfold lkMaxSmallNat; omega
          have hnotSmall : ¬ aVal + 1 ≤ lkMaxSmallNat := by unfold lkMaxSmallNat; omega
          have hnl1 : limbLenNat (aVal + 1) = 1 := by
            rw [hsuccEq]
            exact limbLenNat_singleton_of_ne_zero (v := 0x8000000000000000#64) (by decide)
          refine wp_call_spec hAllocU64 ?_
          dsimp only [vals, Arg.val]
          refine ⟨regs, live, rm, LkNatMem a aVal ⋆ R, by framecalc using hm, ?_⟩
          rintro p m1 (⟨rfl, regs', hgeom', hm1⟩ |
            ⟨regs', lp, lcap, zcap, hgeom', hpNe, hpSc, hpMod, hlpNe, hlpNeP, hlpMod,
              h8le, h24le, hlpNone, hpNone, hm1⟩)
          · dsimp only [wp]; refine hQ 0#64 m1 ?_
            unfold LkNatOut; simp only [hnotSmall, ↓reduceIte]
            exact Or.inl ⟨trivial, regs', hgeom', hm1⟩
          · dsimp only [wp]; refine hQ p m1 ?_
            unfold LkNatOut; simp only [hnotSmall, ↓reduceIte]
            exact Or.inr ⟨regs', lp, [0x8000000000000000#64], lcap, zcap,
              hgeom', hpNe, hpSc, hpMod, hlpNe, hlpNeP, hlpMod,
              by simp [hnl1], Nat.zero_lt_succ 0, by decide,
              by rw [limbsVal_singleton, hsuccEq]; rfl,
              by simpa using h8le, h24le, hlpNone, hpNone, by simpa using hm1⟩
  · obtain ⟨_, _, _, _, _, _, haSc, _⟩ :=
      lkNatMem_mpz_props (o := a) (n := aVal)
        (R := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) (by omega)
        (sep_cast hm (by ac_rfl))
    have haEv : (a &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar haSc
    sym =>
      fsteps
      ftactic =>
        refine wp_call_spec hAddU64 ?_
        dsimp only [vals, Arg.val]
        refine ⟨regs, live, rm, aVal, R, by omega, hm, ?_⟩
        intro p m1 hout; dsimp only [wp]; exact hQ p m1 hout

private theorem loadVal_mpz_size {e : LkHeapObj} {p : BitVec 64} {ma ms : BitVec 32}
    {md : BitVec 64} {ls : List (BitVec 64)} {lc : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hpay : e.pay = .mpz ma ms md ls lc) (hm : (e.atPtr p ⋆ F) m) :
    loadVal m i32 (p + 12#64) = some ms := by
  unfold LkHeapObj.atPtr at hm; rw [hpay] at hm; unfold LkObjPayload.atPtr at hm
  dsimp only at hm
  exact loadVal_cell (by decide)
    (R := LeanObjHdr.bytesRep.atPtr p e.hdr ⋆ cell (t := i32) (p + 8#64) ma ⋆
      cell64 (p + 16#64) md ⋆ region (p + 24#64) (e.cap - 24) ⋆
      (if md = 0#64 then emp
       else array64 md ls ⋆
         region (md + BitVec.ofNat 64 (ls.length * 8)) (lc - ls.length * 8)) ⋆ F)
    (sep_cast hm (by ac_rfl))

theorem lk_nat_add_wp (Γ : Env)
    (hAllocU64 : Γ.Has "lk_alloc_mpz_u64" lkAllocMpzU64Spec)
    (hAddU64 : Γ.Has "lk_mpz_add_u64" lkMpzAddU64Spec)
    (hAddMpz : Γ.Has "lk_mpz_add_mpz" lkMpzAddMpzSpec) :
    ∀ xs m Q X, lkNatAddSpec xs m Q X → Func.wp Γ lk_nat_add.body xs m Q X := by
  rintro ⟨rt, _pool, a, b, ⟨⟩⟩ m Q X ⟨regs, live, rm, aVal, bVal, R, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_add, lk_nat_add_body]
  t_wp_unfold
  by_cases ha : aVal ≤ lkMaxSmallNat
  · by_cases hb : bVal ≤ lkMaxSmallNat
    · have ⟨haSc, haUnbox, hbSc, hbUnbox⟩ :
          isTaggedScalar a = true ∧ (lkUnbox a).toNat = aVal ∧
          isTaggedScalar b = true ∧ (lkUnbox b).toNat = bVal := by
        rcases sep_or_l.mp (sep_cast hm (by ac_rfl) :
          (LkNatPairMem a b aVal bVal ⋆
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m) with hAlias | hDisj
        · rw [sep_pure_l, sep_pure_l] at hAlias
          obtain ⟨rfl, rfl, hmA⟩ := hAlias
          obtain ⟨_, h1, h2, _⟩ := lkNatMem_scalar_props ha hmA
          exact ⟨h1, h2, h1, h2⟩
        · obtain ⟨_, h1, h2, _⟩ := lkNatMem_scalar_props ha (sep_cast hDisj (by ac_rfl) :
            (LkNatMem a aVal ⋆ (LkNatMem b bVal ⋆ MultiHeapInv rt regs live ⋆
              lkRtMetaMem rt rm ⋆ R)) m)
          obtain ⟨_, h3, h4, _⟩ := lkNatMem_scalar_props hb (sep_cast hDisj (by ac_rfl) :
            (LkNatMem b bVal ⋆ (LkNatMem a aVal ⋆ MultiHeapInv rt regs live ⋆
              lkRtMetaMem rt rm ⋆ R)) m)
          exact ⟨h1, h2, h3, h4⟩
      have haOdd : (a &&& 1#64) ≠ 0#64 := bne_iff_ne.mp haSc
      have hbOdd : (b &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hbSc
      have hsumLt64 : aVal + bVal < 2 ^ 64 := by unfold lkMaxSmallNat at ha hb; omega
      let s : BitVec 64 := (a >>> 1) + (b >>> 1)
      have hsToNat : s.toNat = aVal + bVal := by
        change (lkUnbox a + lkUnbox b).toNat = aVal + bVal
        rw [BitVec.toNat_add, haUnbox, hbUnbox, Nat.mod_eq_of_lt hsumLt64]
      have hsBv : s = BitVec.ofNat 64 (aVal + bVal) := by
        apply BitVec.eq_of_toNat_eq; rw [hsToNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsumLt64]
      refine ⟨fun _ => ⟨fun _ => ⟨fun hule => ?_, fun hnule => ?_⟩, fun hbe => absurd hbe hbOdd⟩,
        fun hae => absurd hae haOdd⟩
      · change s.ule 0x7FFFFFFFFFFFFFFF#64 = true at hule
        have hsumLe : aVal + bVal ≤ lkMaxSmallNat := by
          have : s.toNat ≤ (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat := by
            simpa [BitVec.ule] using hule
          rw [hsToNat] at this; exact this
        refine hQ ((s <<< 1) ||| 1#64) m ?_
        unfold LkNatOut; simp only [hsumLe, ↓reduceIte]
        exact ⟨by rw [hsBv]; rfl, regs, sameRegionsGeom_refl regs, sep_cast hm (by ac_rfl)⟩
      · change s.ule 0x7FFFFFFFFFFFFFFF#64 = false at hnule
        have hsumGt : ¬ aVal + bVal ≤ lkMaxSmallNat := by
          have : ¬ s.toNat ≤ (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat := by
            simpa [BitVec.ule] using hnule
          rw [hsToNat] at this; exact this
        have hsNe0 : s ≠ 0#64 := fun hz => by
          have := congrArg BitVec.toNat hz; rw [hsToNat] at this
          change aVal + bVal = 0 at this; unfold lkMaxSmallNat at hsumGt; omega
        have hnl1 : limbLenNat (aVal + bVal) = 1 := by
          rw [← hsToNat]; exact limbLenNat_singleton_of_ne_zero hsNe0
        refine wp_call_spec hAllocU64 ?_; dsimp only [vals, Arg.val]
        refine ⟨regs, live, rm, LkNatPairMem a b aVal bVal ⋆ R, sep_cast hm (by ac_rfl), ?_⟩
        rintro p m1 (⟨rfl, regs', hgeom', hm1⟩ |
          ⟨regs', lp, lcap, zcap, hgeom', hpNe, hpSc, hpMod, hlpNe, hlpNeP, hlpMod,
            h8le, h24le, hlpNone, hpNone, hm1⟩)
        · t_wp_unfold; refine hQ 0#64 m1 ?_
          unfold LkNatOut; simp only [hsumGt, ↓reduceIte]
          exact Or.inl ⟨trivial, regs', hgeom', hm1⟩
        · t_wp_unfold; refine hQ p m1 ?_
          unfold LkNatOut; simp only [hsumGt, ↓reduceIte]
          exact Or.inr ⟨regs', lp, [s], lcap, zcap,
            hgeom', hpNe, hpSc, hpMod, hlpNe, hlpNeP, hlpMod,
            by simp [hnl1], Nat.zero_lt_succ 0, by simpa using hsNe0,
            by rw [limbsVal_singleton, hsToNat],
            by simpa using h8le, h24le, hlpNone, hpNone, hm1⟩
    · have hgtB := Nat.lt_of_not_le hb
      have hDisj : (LkNatMem a aVal ⋆ LkNatMem b bVal ⋆
          MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m := by
        rcases sep_or_l.mp (sep_cast hm (by ac_rfl) :
          (LkNatPairMem a b aVal bVal ⋆
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m) with hAlias | hD
        · rw [sep_pure_l, sep_pure_l] at hAlias; exact absurd (hAlias.2.1 ▸ ha) hb
        · exact sep_cast hD (by ac_rfl)
      obtain ⟨haEq, haSc, haUnbox, hmB⟩ := lkNatMem_scalar_props (o := a)
        (R := LkNatMem b bVal ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)
        ha (sep_cast hDisj (by ac_rfl))
      obtain ⟨_, _, _, _, _, _, hbSc, _⟩ := lkNatMem_mpz_props (o := b) (n := bVal)
        (R := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) hgtB (sep_cast hmB (by ac_rfl))
      have haOdd : (a &&& 1#64) ≠ 0#64 := bne_iff_ne.mp haSc
      have hbEv : (b &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar hbSc
      refine ⟨fun _ => ⟨fun hbn => absurd hbEv hbn, fun _ => ?_⟩, fun hae => absurd hae haOdd⟩
      refine wp_call_spec hAddU64 ?_; dsimp only [vals, Arg.val]
      refine ⟨regs, live, rm, bVal, R, hgtB, sep_cast hmB (by ac_rfl), fun p m1 hout => ?_⟩
      t_wp_unfold
      rw [show (a >>> 1).toNat = aVal from haUnbox, Nat.add_comm bVal aVal] at hout
      refine hQ p m1 (lkNatOut_mono (fun m0 hm0 => ?_) hout)
      have hA : (LkNatMem a aVal ⋆ (LkNatMem b bVal ⋆ R)) m0 := by
        unfold LkNatMem; simp only [ha, ↓reduceIte]; rw [sep_pure_l, emp_sep]; exact ⟨haEq, hm0⟩
      exact sep_mono (fun _ h => Or.inr h) (sep_cast hA (by ac_rfl))
  · have hgtA := Nat.lt_of_not_le ha
    by_cases hb : bVal ≤ lkMaxSmallNat
    · have hDisj : (LkNatMem a aVal ⋆ LkNatMem b bVal ⋆
          MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m := by
        rcases sep_or_l.mp (sep_cast hm (by ac_rfl) :
          (LkNatPairMem a b aVal bVal ⋆
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m) with hAlias | hD
        · rw [sep_pure_l, sep_pure_l] at hAlias; exact absurd (hAlias.2.1 ▸ hb) ha
        · exact sep_cast hD (by ac_rfl)
      obtain ⟨hbEq, hbSc, hbUnbox, hmA⟩ := lkNatMem_scalar_props (o := b)
        (R := LkNatMem a aVal ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)
        hb (sep_cast hDisj (by ac_rfl))
      obtain ⟨_, _, _, _, _, _, haSc, _⟩ := lkNatMem_mpz_props (o := a) (n := aVal)
        (R := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) hgtA (sep_cast hmA (by ac_rfl))
      have haEv : (a &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar haSc
      have hbOdd : (b &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hbSc
      refine ⟨fun han => absurd haEv han, fun _ => ⟨fun _ => ?_, fun hbe => absurd hbe hbOdd⟩⟩
      refine wp_call_spec hAddU64 ?_; dsimp only [vals, Arg.val]
      refine ⟨regs, live, rm, aVal, R, hgtA, sep_cast hmA (by ac_rfl), fun p m1 hout => ?_⟩
      t_wp_unfold; rw [show (b >>> 1).toNat = bVal from hbUnbox] at hout
      refine hQ p m1 (lkNatOut_mono (fun m0 hm0 => ?_) hout)
      have hB : (LkNatMem b bVal ⋆ (LkNatMem a aVal ⋆ R)) m0 := by
        unfold LkNatMem; simp only [hb, ↓reduceIte]; rw [sep_pure_l, emp_sep]; exact ⟨hbEq, hm0⟩
      exact sep_mono (fun _ h => Or.inr h) (sep_cast hB (by ac_rfl))
    · have hgtB := Nat.lt_of_not_le hb
      rcases sep_or_l.mp (sep_cast hm (by ac_rfl) :
        (LkNatPairMem a b aVal bVal ⋆
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m) with hAlias | hD
      · rw [sep_pure_l, sep_pure_l] at hAlias
        obtain ⟨hab, hveq, hmA0⟩ := hAlias; subst hab; subst hveq
        obtain ⟨eA, maA, msA, mdA, lsA, lcA, haSc, hpayA, _, _, _, _, _, _, hmA⟩ :=
          lkNatMem_mpz_props hgtA hmA0
        have haEv : (a &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar haSc
        have hldA := loadVal_mpz_size hpayA hmA
        refine ⟨fun han => absurd haEv han, fun _ => ⟨fun hbn => absurd haEv hbn, fun _ => ?_⟩⟩
        refine ⟨msA, hldA, msA, hldA,
          fun hlt => absurd hlt (by simp [BitVec.ult]), fun _ => ?_⟩
        refine wp_call_spec hAddMpz ?_; dsimp only [vals, Arg.val]
        refine ⟨regs, live, rm, aVal, aVal, R, hgtA, hgtA, Nat.le_refl _, hm, ?_⟩
        intro p m1 hout; t_wp_unfold; exact hQ p m1 hout
      · obtain ⟨eA, maA, msA, mdA, lsA, lcA, haSc, hpayA, hwfA, hmdA, _, hposA, htopA,
          hvalA, hmA⟩ := lkNatMem_mpz_props hgtA (sep_cast hD (by ac_rfl) :
            (LkNatMem a aVal ⋆ (LkNatMem b bVal ⋆ MultiHeapInv rt regs live ⋆
              lkRtMetaMem rt rm ⋆ R)) m)
        obtain ⟨eB, maB, msB, mdB, lsB, lcB, hbSc, hpayB, hwfB, hmdB, _, hposB, htopB,
          hvalB, hmAB⟩ := lkNatMem_mpz_props hgtB (sep_cast hmA (by ac_rfl) :
            (LkNatMem b bVal ⋆ (eA.atPtr a ⋆ MultiHeapInv rt regs live ⋆
              lkRtMetaMem rt rm ⋆ R)) m)
        have haEv : (a &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar haSc
        have hbEv : (b &&& 1#64) = 0#64 := and_one_eq_zero_of_not_scalar hbSc
        have hszA : msA.toNat = lsA.length := by rw [hpayA] at hwfA; exact (hwfA.2.2.2.2 hmdA).1
        have hszB : msB.toNat = lsB.length := by rw [hpayB] at hwfB; exact (hwfB.2.2.2.2 hmdB).1
        have hlenA : lsA.length = limbLenNat aVal := by
          rw [← hvalA]; exact limbLenNat_eq_of_nonzero_last hposA htopA
        have hlenB : lsB.length = limbLenNat bVal := by
          rw [← hvalB]; exact limbLenNat_eq_of_nonzero_last hposB htopB
        have hldA := loadVal_mpz_size hpayA hmA
        have hldB := loadVal_mpz_size hpayB hmAB
        have hmSwap : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
            LkNatPairMem b a bVal aVal ⋆ R) m := by
          have h1 : ((LkNatMem b bVal ⋆ LkNatMem a aVal) ⋆
              (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R)) m := sep_cast hD (by ac_rfl)
          exact sep_cast (sep_mono (P' := LkNatPairMem b a bVal aVal)
            (fun _ h => Or.inr h) h1) (by ac_rfl)
        refine ⟨fun han => absurd haEv han, fun _ => ⟨fun hbn => absurd hbEv hbn, fun _ => ?_⟩⟩
        refine ⟨msA, hldA, msB, hldB, fun hlt => ?_, fun hnlt => ?_⟩
        · have hltN : msA.toNat < msB.toNat := by simpa [BitVec.ult] using hlt
          have hleBA : limbLenNat aVal ≤ limbLenNat bVal :=
            Nat.le_of_lt (by rwa [← hlenA, ← hlenB, ← hszA, ← hszB])
          refine wp_call_spec hAddMpz ?_; dsimp only [vals, Arg.val]
          refine ⟨regs, live, rm, bVal, aVal, R, hgtB, hgtA, hleBA, hmSwap, fun p m1 hout => ?_⟩
          t_wp_unfold; rw [Nat.add_comm bVal aVal] at hout
          refine hQ p m1 (lkNatOut_mono (fun m0 hm0 => ?_) hout)
          rcases sep_or_l.mp hm0 with hAl | hDj
          · rw [sep_pure_l, sep_pure_l] at hAl; obtain ⟨rfl, rfl, h1⟩ := hAl
            exact sep_mono (fun _ h => Or.inl ⟨rfl, rfl, h⟩) h1
          · exact sep_mono (fun _ h => Or.inr h) (sep_cast hDj (by ac_rfl))
        · have hgeN : msB.toNat ≤ msA.toNat :=
            Nat.le_of_not_lt (by simpa [BitVec.ult] using hnlt)
          have hleAB : limbLenNat bVal ≤ limbLenNat aVal := by
            rwa [← hlenA, ← hlenB, ← hszA, ← hszB]
          refine wp_call_spec hAddMpz ?_; dsimp only [vals, Arg.val]
          refine ⟨regs, live, rm, aVal, bVal, R, hgtA, hgtB, hleAB, hm, fun p m1 hout => ?_⟩
          t_wp_unfold; exact hQ p m1 hout

end

end LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
