/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CC.Program
public import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude

/-!
# `GrindCheckers.CC.Proofs1`: WP Proofs for CC Primitives

Verifies (`<= std3`) the 6 core array/UF/unlink functions:
`cc_init_arrays`, `cc_push_use`, `cc_build_uses`, `cc_find`, `cc_merge`, and `cc_sig_unlink`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.CC

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers.Common
export Common (idx32_nat idx32_bv idx32_add_bv setWidth64_toNat_32 bv64_add1_toNat)

/-! ## 1. Pure Array, Arithmetic, & `SoundUFRel` Helpers -/

public theorem cc_arg_val_var {t : Ty} (x : Val t) : Arg.val (.var x) = x := rfl
public theorem cc_arg_val_imm {t : Ty} (c : Val t) : Arg.val (.imm c) = c := rfl

private theorem lt_2p60_of_lt_2p32 {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ 60 :=
  Nat.lt_trans h (by decide)

private theorem bv32_toNat_lt60 (w : BitVec 32) : w.toNat < 2 ^ 60 :=
  lt_2p60_of_lt_2p32 w.isLt

public theorem addr_mul4_eq (base idx : BitVec 64) :
    base + idx * 4 = base + BitVec.ofNat 64 (4 * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl, BitVec.toNat_ofNat,
    Nat.mul_comm]

public theorem addr_mul4_c_add (base : BitVec 64) (c : Nat) (n idx : BitVec 64)
    (hc : c < 2 ^ 16) (h : c * n.toNat + idx.toNat < 2 ^ 60) :
    base + (BitVec.ofNat 64 c * n + idx) * 4 =
      base + BitVec.ofNat 64 (4 * (c * n.toNat + idx.toNat)) := by
  rw [addr_mul4_eq]
  congr 1; refine congrArg (fun x => BitVec.ofNat 64 (4 * x)) ?_
  have hc64 : c < 2 ^ 64 := Nat.lt_trans hc (by decide)
  have hlt64 : c * n.toNat + idx.toNat < 2 ^ 64 := Nat.lt_trans h (by decide : 2 ^ 60 < 2 ^ 64)
  have hcn64 : c * n.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ idx.toNat) hlt64
  have hcn : (BitVec.ofNat 64 c * n).toNat = c * n.toNat := by
    rw [BitVec.toNat_mul, toNat_ofNat_lt64 hc64, Nat.mod_eq_of_lt hcn64]
  rw [BitVec.toNat_add, hcn, Nat.mod_eq_of_lt hlt64]

private theorem addr_mul4_add (base n idx : BitVec 64) (h : n.toNat + idx.toNat < 2 ^ 60) :
    base + (n + idx) * 4 = base + BitVec.ofNat 64 (4 * (n.toNat + idx.toNat)) := by
  simpa only [BitVec.ofNat_one, BitVec.one_mul, Nat.one_mul] using
    addr_mul4_c_add base 1 n idx (by decide) (by simpa only [Nat.one_mul] using h)

public theorem idx32_mul_add_bv (c : Nat) (n i : BitVec 64) (hc : c < 2 ^ 16)
    (h : c * n.toNat + i.toNat < 2 ^ 60) :
    ((BitVec.ofNat 64 c * n + i) * 4#64).toNat / 4 = c * n.toNat + i.toNat := by
  have hcn : (BitVec.ofNat 64 c * n).toNat = c * n.toNat := by
    have hc64 : c < 2 ^ 64 := Nat.lt_trans hc (by decide)
    have hcn64 : c * n.toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ i.toNat) (Nat.lt_trans h (by decide))
    rw [BitVec.toNat_mul, toNat_ofNat_lt64 hc64, Nat.mod_eq_of_lt hcn64]
  have h1 := idx32_add_bv (BitVec.ofNat 64 c * n) i (by rw [hcn]; exact h)
  rwa [hcn] at h1

public theorem bv64_step_le {x n : BitVec 64} (hlt : x.toNat < n.toNat) (hn : n.toNat < 2 ^ 60) :
    (x + 1#64).toNat ≤ n.toNat := by
  change (x + 1).toNat ≤ n.toNat
  have hlt64 : x.toNat + 1 < 2 ^ 64 :=
    Nat.lt_trans (Nat.succ_lt_succ hlt) (Nat.lt_trans (Nat.succ_lt_succ hn)
      (by decide : (2 ^ 60).succ < 2 ^ 64))
  rw [bv64_add1_toNat x hlt64]
  exact hlt

public theorem bv64_step_sub_lt {x n : BitVec 64} (hlt : x.toNat < n.toNat)
    (hn : n.toNat < 2 ^ 60) : n.toNat - (x + 1#64).toNat < n.toNat - x.toNat := by
  change n.toNat - (x + 1).toNat < n.toNat - x.toNat
  have hlt64 : x.toNat + 1 < 2 ^ 64 :=
    Nat.lt_trans (Nat.succ_lt_succ hlt) (Nat.lt_trans (Nat.succ_lt_succ hn)
      (by decide : (2 ^ 60).succ < 2 ^ 64))
  rw [bv64_add1_toNat x hlt64]
  exact Nat.sub_succ_lt_self n.toNat x.toNat hlt

public theorem lt_of_ult_true {a b : BitVec 64} (h : a.ult b = true) : a.toNat < b.toNat := by
  unfold BitVec.ult at h; exact decide_eq_true_eq.mp h

public theorem le_of_ult_false {a b : BitVec 64} (h : a.ult b = false) : b.toNat ≤ a.toNat := by
  unfold BitVec.ult at h; exact Nat.not_lt.mp (decide_eq_false_iff_not.mp h)

public theorem le_of_ule_true {a b : BitVec 64} (h : a.ule b = true) : a.toNat ≤ b.toNat := by
  unfold BitVec.ule at h; exact decide_eq_true_eq.mp h

public theorem lt_of_ule_false {a b : BitVec 64} (h : a.ule b = false) : b.toNat < a.toNat := by
  unfold BitVec.ule at h; exact Nat.not_le.mp (decide_eq_false_iff_not.mp h)

private theorem bv64_setWidth32_toNat (x : BitVec 64) (hx : x.toNat < 2 ^ 32) :
    (BitVec.setWidth 32 x).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]

private theorem bv64_setWidth32_roundtrip (x : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, setWidth64_toNat_32, Nat.mod_eq_of_lt x.isLt]

private theorem getD0_set_self (ws : List (BitVec 32)) (k : Nat) (v : BitVec 32)
    (hk : k < ws.length) : (ws.set k v).getD k 0#32 = v :=
  getD_set_self ws k v 0#32 hk

private theorem getD0_set_ne (ws : List (BitVec 32)) (k j : Nat) (v : BitVec 32) (hne : j ≠ k) :
    (ws.set k v).getD j 0#32 = ws.getD j 0#32 :=
  getD_set_ne ws k j v 0#32 hne

public theorem getD0_eq_getElem (ws : List (BitVec 32)) (k : Nat) (hk : k < ws.length) :
    ws.getD k 0#32 = ws[k] :=
  getD_eq_getElem ws k 0#32 hk

private theorem mul_add_lt_mul_add {c d n x y : Nat} (hcd : c < d) (hx : x < n) :
    c * n + x < d * n + y :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _)
    (Nat.le_trans (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n hcd) (Nat.le_add_right _ y))

private theorem mul_add_lt_mul {c d n x : Nat} (hcd : c < d) (hx : x < n) :
    c * n + x < d * n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n hcd)

private theorem mul_add_ne_of_lt {c d n x y : Nat} (hcd : c < d) (hx : x < n) :
    d * n + y ≠ c * n + x :=
  Nat.ne_of_gt (mul_add_lt_mul_add hcd hx)

private theorem mul_add_ne_zero {d n x y : Nat} (hd : 0 < d) (hx : x < n) :
    d * n + y ≠ x := by
  simpa only [Nat.zero_mul, Nat.zero_add] using mul_add_ne_of_lt hd hx

private theorem mul_add_lt_fit {c n x cap len : Nat} (hc : c ≤ 9) (hx : x < n)
    (hfit : 10 * n + cap ≤ len) : c * n + x < len :=
  Nat.lt_of_lt_of_le (mul_add_lt_mul_add (Nat.lt_of_le_of_lt hc (by decide : 9 < 10)) hx) hfit

private theorem ten_mul_add_lt_fit {n j cap len : Nat} (hj : j < cap) (hfit : 10 * n + cap ≤ len) :
    10 * n + j < len :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hfit

public theorem fit_mul_lt_2p60 {c n x len : Nat} (hle : c * n + x < len) (hlen : len < 2 ^ 60) :
    c * n + x < 2 ^ 60 :=
  Nat.lt_trans hle hlen

private theorem soundUF_set_bv {R : Nat → Nat → Prop} (_hR : EquivRel R) {n : Nat}
    {ws : List (BitVec 32)} (huf : SoundUFRel R n ws) {idx : Nat} {val : BitVec 32}
    (hidx : idx < n) (hval : val.toNat < n) (hrel : R idx val.toNat) :
    SoundUFRel R n (ws.set idx val) := by
  refine ⟨by rw [List.length_set]; exact huf.1, fun i hi => ?_⟩
  by_cases heq : i = idx
  · subst heq
    rw [getD0_set_self _ _ _ (Nat.lt_of_lt_of_le hidx huf.1)]
    exact ⟨hval, hrel⟩
  · rw [getD0_set_ne _ _ _ _ heq]
    exact huf.2 i hi

public theorem soundUF_set_ge {R : Nat → Nat → Prop} {n : Nat}
    {ws : List (BitVec 32)} (huf : SoundUFRel R n ws) {idx : Nat} {val : BitVec 32}
    (hidx : n ≤ idx) : SoundUFRel R n (ws.set idx val) := by
  refine ⟨by rw [List.length_set]; exact huf.1, fun i hi => ?_⟩
  rw [getD0_set_ne _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hidx))]
  exact huf.2 i hi

private theorem len_set5 {α : Type} (xs : List α) (a b c d e : α) (i0 i1 i2 i3 i4 : Nat) :
    (((((xs.set i0 a).set i1 b).set i2 c).set i3 d).set i4 e).length = xs.length := by
  simp only [List.length_set]

private theorem len_set3 {α : Type} (xs : List α) (a b c : α) (i0 i1 i2 : Nat) :
    (((xs.set i0 a).set i1 b).set i2 c).length = xs.length := by
  simp only [List.length_set]

private theorem len_set2 {α : Type} (xs : List α) (a b : α) (i0 i1 : Nat) :
    ((xs.set i0 a).set i1 b).length = xs.length := by
  simp only [List.length_set]

private theorem cc_i32_bytes : i32.bytes ≤ 2 ^ 64 := by decide

public theorem load32_step {m : Mem 64} {p a : BitVec 64} {i : Nat}
    {xs : List (BitVec 32)} {R : Mem 64 → Prop} {P : BitVec 32 → Prop}
    (hi : i < xs.length) (hm : (array (t := i32) a xs ⋆ R) m)
    (heq : p = a + BitVec.ofNat 64 (4 * i)) (hk : P xs[i]) :
    ∃ v, loadVal m i32 p = some v ∧ P v := by
  have h := loadVal_array (t := i32) cc_i32_bytes hi hm
  change loadVal m i32 (a + BitVec.ofNat 64 (4 * i)) = some xs[i] at h
  exact ⟨xs[i], heq ▸ h, hk⟩

public theorem load32_with {m : Mem 64} {p a : BitVec 64} {i : Nat}
    {xs : List (BitVec 32)} {R : Mem 64 → Prop} {P : BitVec 32 → Prop}
    (hi : i < xs.length) (hm : (array (t := i32) a xs ⋆ R) m)
    (heq : p = a + BitVec.ofNat 64 (4 * i)) (hk : ∀ v, v = xs[i] → P v) :
    ∃ v, loadVal m i32 p = some v ∧ P v :=
  load32_step hi hm heq (hk xs[i] rfl)

public theorem store32_step {m : Mem 64} {p a : BitVec 64} {i : Nat}
    {xs : List (BitVec 32)} (v : BitVec 32) {R : Mem 64 → Prop} {P : Prop}
    (hi : i < xs.length) (hm : (array (t := i32) a xs ⋆ R) m)
    (heq : p = a + BitVec.ofNat 64 (4 * i))
    (hk : (array (t := i32) a (xs.set i v) ⋆ R) (storeMem m i32 p v) → P) :
    storeOk m i32 p ∧ P := by
  obtain ⟨h1, h2⟩ := store_array v (t := i32) cc_i32_bytes hi hm
  change storeOk m i32 (a + BitVec.ofNat 64 (4 * i)) at h1
  change (array (t := i32) a (xs.set i v) ⋆ R)
    (storeMem m i32 (a + BitVec.ofNat 64 (4 * i)) v) at h2
  rw [← heq] at h1 h2
  exact ⟨h1, hk h2⟩

public theorem sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := sep_cast h (by ac_rfl)

public theorem sep_assoc_l {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m := sep_cast h (by ac_rfl)

public theorem sep_swap12 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (B ⋆ (A ⋆ C)) m := sep_cast h (by ac_rfl)

public theorem sep_unswap12 {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (A ⋆ C)) m) : (A ⋆ B ⋆ C) m := sep_cast h (by ac_rfl)

private theorem one_mul_add_lt_mul {d n x : Nat} (hd : 1 < d) (hx : x < n) :
    n + x < d * n := by
  simpa only [Nat.one_mul] using mul_add_lt_mul hd hx

/-! ## 2. WP Proofs (Primitives & Unlink) -/

/-- `cc_init_arrays` satisfies `initArraysSpec`. -/
public theorem cc_init_arrays_wp (Γ : Env) :
    ∀ xs m Q X, initArraysSpec xs m Q X → Func.wp Γ cc_init_arrays_body xs m Q X := by
  rintro ⟨work, n, cap, ⟨⟩⟩ mem Q X ⟨ws, F, hm, hn1, hcap1, hfit, hwlt, hQ⟩
  unfold Func.wp cc_init_arrays_body
  wp_unfold
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) ml => ∃ ws' : List (BitVec 32),
      ws'.length = ws.length ∧ i.toNat ≤ n.toNat ∧
      (∀ k < i.toNat, ws'.getD k 0#32 = BitVec.ofNat 32 k) ∧
      (array (t := i32) work ws' ⋆ F) ml)
    (fun (i, ()) _ => n.toNat - i.toNat)
    (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
  · wp_unfold
    exact hJ (0#64, ()) mem ⟨ws, rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩
  · rcases hi with ⟨ws', hwl, hile, hinit, hml⟩
    have hn60 : n.toNat < 2 ^ 60 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left n.toNat (by decide : 0 < 10))
        (Nat.le_trans (Nat.le_add_right _ cap.toNat) hfit)) hwlt
    dsimp only [Blocks.get_here]
    wp_unfold
    refine ⟨fun hcB => ?_, fun hncB => ?_⟩
    · have hc : i.toNat < n.toNat := lt_of_ult_true hcB
      have hi0 : i.toNat < ws'.length :=
        hwl.symm ▸ (by simpa only [Nat.zero_mul, Nat.zero_add] using
          mul_add_lt_fit (c := 0) (by decide) hc hfit)
      have h1lt : n.toNat + i.toNat < ws'.length :=
        hwl.symm ▸ (by simpa only [Nat.one_mul] using
          mul_add_lt_fit (c := 1) (by decide) hc hfit)
      have h2lt : 2 * n.toNat + i.toNat < ws'.length :=
        hwl.symm ▸ mul_add_lt_fit (c := 2) (by decide) hc hfit
      have h4lt : 4 * n.toNat + i.toNat < ws'.length :=
        hwl.symm ▸ mul_add_lt_fit (c := 4) (by decide) hc hfit
      have h5lt : 5 * n.toNat + i.toNat < ws'.length :=
        hwl.symm ▸ mul_add_lt_fit (c := 5) (by decide) hc hfit
      have ha0 : work + i * 4 = work + BitVec.ofNat 64 (4 * i.toNat) := addr_mul4_eq work i
      have ha1 : work + (n + i) * 4 = work + BitVec.ofNat 64 (4 * (n.toNat + i.toNat)) :=
        addr_mul4_add work n i (Nat.lt_trans (hwl ▸ h1lt) hwlt)
      have ha2 : work + (2 * n + i) * 4 =
          work + BitVec.ofNat 64 (4 * (2 * n.toNat + i.toNat)) :=
        addr_mul4_c_add work 2 n i (by decide) (fit_mul_lt_2p60 (hwl ▸ h2lt) hwlt)
      have ha4 : work + (4 * n + i) * 4 =
          work + BitVec.ofNat 64 (4 * (4 * n.toNat + i.toNat)) :=
        addr_mul4_c_add work 4 n i (by decide) (fit_mul_lt_2p60 (hwl ▸ h4lt) hwlt)
      have ha5 : work + (5 * n + i) * 4 =
          work + BitVec.ofNat 64 (4 * (5 * n.toNat + i.toNat)) :=
        addr_mul4_c_add work 5 n i (by decide) (fit_mul_lt_2p60 (hwl ▸ h5lt) hwlt)
      refine store32_step (BitVec.setWidth 32 i) hi0 hml ha0 fun hm1 => ?_
      refine store32_step 1#32 (by rw [List.length_set]; exact h1lt) hm1 ha1 fun hm2 => ?_
      refine store32_step 4294967295#32 (by rw [List.length_set, List.length_set]; exact h2lt)
        hm2 ha2 fun hm3 => ?_
      refine store32_step 4294967295#32 (by rw [len_set3]; exact h4lt) hm3 ha4 fun hm4 => ?_
      refine store32_step 4294967295#32 (by rw [List.length_set, len_set3]; exact h5lt)
        hm4 ha5 fun hm5 => ?_
      have hi1 : (i + 1).toNat = i.toNat + 1 :=
        bv64_add1_toNat i (Nat.lt_trans (Nat.succ_lt_succ hc)
          (Nat.lt_trans (Nat.succ_lt_succ hn60) (by decide : (2 ^ 60).succ < 2 ^ 64)))
      refine ih (i + 1, ()) _ (bv64_step_sub_lt hc hn60)
        ⟨_, by rw [len_set5, hwl], hi1 ▸ hc, ?_, hm5⟩
      intro k hk
      rw [hi1] at hk
      have hkn : k < n.toNat := Nat.lt_of_lt_of_le hk hc
      rw [getD0_set_ne _ _ _ _ (mul_add_ne_zero (by decide) hkn).symm,
        getD0_set_ne _ _ _ _ (mul_add_ne_zero (by decide) hkn).symm,
        getD0_set_ne _ _ _ _ (mul_add_ne_zero (by decide) hkn).symm,
        getD0_set_ne _ _ _ _ (by simpa only [Nat.one_mul] using
          (mul_add_ne_zero (d := 1) (by decide) hkn).symm)]
      by_cases hki : k = i.toNat
      · subst hki
        rw [getD0_set_self _ _ _ hi0]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      · rw [getD0_set_ne _ _ _ _ hki]
        exact hinit k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hki)
    · have hiEq : i.toNat = n.toNat := Nat.le_antisymm hile (le_of_ult_false hncB)
      have hinitN : ∀ k < n.toNat, ws'.getD k 0#32 = BitVec.ofNat 32 k := hiEq ▸ hinit
      have hcap60 : cap.toNat < 2 ^ 60 :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hfit) hwlt
      refine wp_loop_inv (ts := [i64])
        (fun (j, ()) ml2 => ∃ ws2 : List (BitVec 32),
          ws2.length = ws.length ∧ j.toNat ≤ cap.toNat ∧
          (∀ k < n.toNat, ws2.getD k 0#32 = BitVec.ofNat 32 k) ∧
          (array (t := i32) work ws2 ⋆ F) ml2)
        (fun (j, ()) _ => cap.toNat - j.toNat)
        (fun J2 hJ2 => ?_) (fun J2 (j, ()) ml2 hj ih2 => ?_)
      · wp_unfold
        exact hJ2 (0#64, ()) ml ⟨ws', hwl, Nat.zero_le _, hinitN, hml⟩
      · rcases hj with ⟨ws2, hwl2, hjle, hinit2, hml2⟩
        dsimp only [Blocks.get_here]
        wp_unfold
        refine ⟨fun hcB => ?_, fun _ => hQ ws2 ml2 hwl2 hinit2 hml2⟩
        have hc : j.toNat < cap.toNat := lt_of_ult_true hcB
        have h10lt : 10 * n.toNat + j.toNat < ws2.length :=
          hwl2.symm ▸ ten_mul_add_lt_fit hc hfit
        have ha10 : work + (10 * n + j) * 4 =
            work + BitVec.ofNat 64 (4 * (10 * n.toNat + j.toNat)) :=
          addr_mul4_c_add work 10 n j (by decide) (fit_mul_lt_2p60 (hwl2 ▸ h10lt) hwlt)
        refine store32_step 4294967295#32 h10lt hml2 ha10 fun hm1 => ?_
        refine ih2 (j + 1, ()) _ (bv64_step_sub_lt hc hcap60)
          ⟨_, by rw [List.length_set, hwl2], bv64_step_le hc hcap60, ?_, hm1⟩
        intro k hk
        rw [getD0_set_ne _ _ _ _ (mul_add_ne_zero (d := 10) (by decide) hk).symm]
        exact hinit2 k hk

/-- `cc_push_use` satisfies `pushUseSpec`. -/
public theorem cc_push_use_wp (Γ : Env) :
    ∀ xs m Q X, pushUseSpec xs m Q X → Func.wp Γ cc_push_use_body xs m Q X := by
  rintro ⟨work, n, child, pnode, edgeCnt, ⟨⟩⟩ mem Q X ⟨ws, F, hm, hwlen, hwlt, hec, hQ⟩
  unfold Func.wp cc_push_use_body
  wp_unfold
  refine ⟨fun hchB => ?_, fun _ => hQ edgeCnt ws mem rfl hec (fun _ _ => rfl) hm⟩
  have hch : child.toNat < n.toNat := lt_of_ult_true hchB
  have hn60 : n.toNat < 2 ^ 60 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left n.toNat (by decide : 0 < 10)) hwlen)
      hwlt
  have h2n64 : 2 * n.toNat < 2 ^ 64 := by
    have h1 : 2 * n.toNat < 2 * 2 ^ 60 := Nat.mul_lt_mul_of_pos_left hn60 (by decide)
    exact Nat.lt_trans h1 (by decide : 2 * 2 ^ 60 < 2 ^ 64)
  have h2n_eq : (2#64 * n).toNat = 2 * n.toNat := by
    rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt h2n64]
  refine ⟨fun hecLtB => ?_, fun _ => hQ edgeCnt ws mem rfl hec (fun _ _ => rfl) hm⟩
  have hecLt : edgeCnt.toNat < 2 * n.toNat := h2n_eq ▸ lt_of_ult_true hecLtB
  have h6lt : 6 * n.toNat + edgeCnt.toNat < ws.length := by
    have h1 : 6 * n.toNat + edgeCnt.toNat < 6 * n.toNat + 2 * n.toNat :=
      Nat.add_lt_add_left hecLt _
    have h2 : 6 * n.toNat + 2 * n.toNat = 8 * n.toNat := by rw [← Nat.add_mul]
    exact Nat.lt_of_lt_of_le (h2 ▸ h1)
      (Nat.le_trans (Nat.mul_le_mul_right n.toNat (by decide : 8 ≤ 10)) hwlen)
  have h8lt : 8 * n.toNat + edgeCnt.toNat < ws.length := by
    have h1 : 8 * n.toNat + edgeCnt.toNat < 8 * n.toNat + 2 * n.toNat :=
      Nat.add_lt_add_left hecLt _
    have h2 : 8 * n.toNat + 2 * n.toNat = 10 * n.toNat := by rw [← Nat.add_mul]
    exact Nat.lt_of_lt_of_le (h2 ▸ h1) hwlen
  have h2lt : 2 * n.toNat + child.toNat < ws.length :=
    Nat.lt_of_lt_of_le (mul_add_lt_mul (c := 2) (d := 10) (by decide) hch) hwlen
  have ha6 : work + (6 * n + edgeCnt) * 4 =
      work + BitVec.ofNat 64 (4 * (6 * n.toNat + edgeCnt.toNat)) :=
    addr_mul4_c_add work 6 n edgeCnt (by decide) (fit_mul_lt_2p60 h6lt hwlt)
  have ha8 : work + (8 * n + edgeCnt) * 4 =
      work + BitVec.ofNat 64 (4 * (8 * n.toNat + edgeCnt.toNat)) :=
    addr_mul4_c_add work 8 n edgeCnt (by decide) (fit_mul_lt_2p60 h8lt hwlt)
  have ha2 : work + (2 * n + child) * 4 =
      work + BitVec.ofNat 64 (4 * (2 * n.toNat + child.toNat)) :=
    addr_mul4_c_add work 2 n child (by decide) (fit_mul_lt_2p60 h2lt hwlt)
  refine store32_step (BitVec.setWidth 32 pnode) h6lt hm ha6 fun hm1 => ?_
  refine load32_step (by rw [List.length_set]; exact h2lt) hm1 ha2 ?_
  refine store32_step
    ((ws.set (6 * n.toNat + edgeCnt.toNat) (BitVec.setWidth 32 pnode))[2 * n.toNat + child.toNat]'(
      by rw [List.length_set]; exact h2lt))
    (by rw [List.length_set]; exact h8lt) hm1 ha8 fun hm2 => ?_
  refine store32_step (BitVec.setWidth 32 edgeCnt) (by rw [len_set2]; exact h2lt) hm2 ha2
    fun hm3 => ?_
  have hec1 : (edgeCnt + 1#64).toNat ≤ 2 * n.toNat := by
    change (edgeCnt + 1).toNat ≤ 2 * n.toNat
    have h2n1 : (2 * n.toNat).succ < 2 ^ 64 :=
      Nat.lt_trans (Nat.succ_lt_succ (Nat.mul_lt_mul_of_pos_left hn60 (by decide : 0 < 2)))
        (by decide : (2 * 2 ^ 60).succ < 2 ^ 64)
    rw [bv64_add1_toNat edgeCnt (Nat.lt_trans (Nat.succ_lt_succ hecLt) h2n1)]
    exact hecLt
  refine hQ (edgeCnt + 1#64) _ _ (by rw [len_set3]) hec1 ?_ hm3
  intro k hk
  rw [getD0_set_ne _ _ _ _ (mul_add_ne_zero (d := 2) (by decide) hk).symm,
    getD0_set_ne _ _ _ _ (mul_add_ne_zero (d := 8) (by decide) hk).symm,
    getD0_set_ne _ _ _ _ (mul_add_ne_zero (d := 6) (by decide) hk).symm]

/-- `cc_build_uses` satisfies `buildUsesSpec`. -/
public theorem cc_build_uses_wp (Γ : Env)
    (hPush : ∀ args m Q X,
      pushUseSpec args m Q X → Γ "cc_push_use" [i64, i64, i64, i64, i64] [i64] args m Q X) :
    ∀ xs m Q X, buildUsesSpec xs m Q X → Func.wp Γ cc_build_uses_body xs m Q X := by
  rintro ⟨prob, work, n, ⟨⟩⟩ mem Q X ⟨ps, ws, F, hm, hpslen, hpslt, hwslen, hwslt, hQ⟩
  have hn60 : n.toNat < 2 ^ 60 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left n.toNat (by decide : 0 < 10)) hwslen)
      hwslt
  unfold Func.wp cc_build_uses_body
  wp_unfold
  refine wp_loop_inv (ts := [i64, i64])
    (fun (edgeCnt, i, ()) ml => ∃ ws' : List (BitVec 32),
      ws'.length = ws.length ∧ i.toNat ≤ n.toNat ∧ edgeCnt.toNat ≤ 2 * n.toNat ∧
      (∀ k < n.toNat, ws'.getD k 0#32 = ws.getD k 0#32) ∧
      (array (t := i32) prob ps ⋆ array (t := i32) work ws' ⋆ F) ml)
    (fun (_, i, ()) _ => n.toNat - i.toNat)
    (fun J hJ => ?_) (fun J (edgeCnt, i, ()) ml hi ih => ?_)
  · wp_unfold
    exact hJ (0#64, 0#64, ()) mem ⟨ws, rfl, Nat.zero_le _, Nat.zero_le _, fun _ _ => rfl, hm⟩
  · rcases hi with ⟨ws', hwl, hile, hec, hpres, hml⟩
    dsimp only [Blocks.get_here]
    wp_unfold
    refine ⟨fun hiLtB => ?_, fun _ => hQ ws' ml hwl hpres hml⟩
    have hiLt : i.toNat < n.toNat := lt_of_ult_true hiLtB
    have hi60 : i.toNat < 2 ^ 60 := Nat.lt_trans hiLt hn60
    have h4i60 : 6 + 4 * i.toNat + 3 < ps.length := by
      have h1 : 4 * (i.toNat + 1) ≤ 4 * n.toNat := Nat.mul_le_mul_left 4 hiLt
      have h2 : 6 + 4 * i.toNat + 3 + 1 = 6 + 4 * (i.toNat + 1) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc]
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) h2)
        (Nat.le_trans (Nat.add_le_add_left h1 6) hpslen)
    have h0lt : 6 + 4 * i.toNat < ps.length :=
      Nat.lt_of_le_of_lt (Nat.le_add_right _ 3) h4i60
    have h2lt : 6 + 4 * i.toNat + 2 < ps.length :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_lt h4i60)
    have hps_lt64 : ps.length < 2 ^ 64 := Nat.lt_trans hpslt (by decide : 2 ^ 60 < 2 ^ 64)
    have h64i : (6 + 4 * i).toNat = 6 + 4 * i.toNat := by
      have h4i64 : 4 * i.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.le_add_left _ 6) (Nat.lt_trans h0lt hps_lt64)
      have h4i' : (4 * i).toNat = 4 * i.toNat := by
        rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt h4i64]
      rw [BitVec.toNat_add, show (6 : BitVec 64).toNat = 6 from rfl, h4i',
        Nat.mod_eq_of_lt (Nat.lt_trans h0lt hps_lt64)]
    have hp0 : prob + (6 + 4 * i) * 4 =
        prob + BitVec.ofNat 64 (4 * (6 + 4 * i.toNat)) := by
      rw [addr_mul4_eq, h64i]
    have hp2 : prob + (6 + 4 * i + 2) * 4 =
        prob + BitVec.ofNat 64 (4 * (6 + 4 * i.toNat + 2)) := by
      rw [addr_mul4_eq]
      congr 1; refine congrArg (fun x => BitVec.ofNat 64 (4 * x)) ?_
      rw [BitVec.toNat_add, h64i, show (2 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_trans h2lt hps_lt64)]
    have hp3 : prob + (6 + 4 * i + 3) * 4 =
        prob + BitVec.ofNat 64 (4 * (6 + 4 * i.toNat + 3)) := by
      rw [addr_mul4_eq]
      congr 1; refine congrArg (fun x => BitVec.ofNat 64 (4 * x)) ?_
      rw [BitVec.toNat_add, h64i, show (3 : BitVec 64).toNat = 3 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_trans h4i60 hps_lt64)]
    have hml_p : (array (t := i32) prob ps ⋆ (array (t := i32) work ws' ⋆ F)) ml :=
      sep_cast hml (by ac_rfl)
    refine load32_step h0lt hml_p hp0 ?_
    refine wp_join_group (ts := [i64])
      (fun (ec', ()) m' => ∃ ws1 : List (BitVec 32),
        ws1.length = ws.length ∧ ec'.toNat ≤ 2 * n.toNat ∧
        (∀ k < n.toNat, ws1.getD k 0#32 = ws.getD k 0#32) ∧
        (array (t := i32) prob ps ⋆ array (t := i32) work ws1 ⋆ F) m')
      ?_ ?_
    · rintro _ ⟨ec', ⟨⟩⟩ m' ⟨ws1, hwl1, hec1, hpres1, hm1⟩
      dsimp only [Blocks.get_here]
      wp_unfold
      exact ih (ec', i + 1, ()) m' (bv64_step_sub_lt hiLt hn60)
        ⟨ws1, hwl1, bv64_step_le hiLt hn60, hec1, hpres1, hm1⟩
    · intro J_ec hJ_ec
      wp_unfold
      refine ⟨fun _ => ?_, fun _ => hJ_ec (edgeCnt, ()) ml ⟨ws', hwl, hec, hpres, hml⟩⟩
      refine load32_step h2lt hml_p hp2 ?_
      refine ⟨fun ec1 m1 => ∃ ws1 : List (BitVec 32),
          ws1.length = ws.length ∧ ec1.1.toNat ≤ 2 * n.toNat ∧
          (∀ k < n.toNat, ws1.getD k 0#32 = ws.getD k 0#32) ∧
          (array (t := i32) prob ps ⋆ array (t := i32) work ws1 ⋆ F) m1,
        X, ?_, ?_, fun _ _ _ _ h => h⟩
      · apply hPush
        refine ⟨ws', array (t := i32) prob ps ⋆ F, sep_cast hml (by ac_rfl),
          hwl ▸ hwslen, hwl ▸ hwslt, hec, fun ec1 ws1 m1 hwl1 hec1 hpr1 hm1 => ?_⟩
        exact ⟨ws1, hwl1.trans hwl, hec1, fun k hk => (hpr1 k hk).trans (hpres k hk),
          sep_cast hm1 (by ac_rfl)⟩
      · rintro ⟨ec1, ⟨⟩⟩ m1 ⟨ws1, hwl1, hec1, hpres1, hm1⟩
        wp_unfold
        refine wp_join_group (ts := [i64])
          (fun (ec', ()) m' => ∃ ws2 : List (BitVec 32),
            ws2.length = ws.length ∧ ec'.toNat ≤ 2 * n.toNat ∧
            (∀ k < n.toNat, ws2.getD k 0#32 = ws.getD k 0#32) ∧
            (array (t := i32) prob ps ⋆ array (t := i32) work ws2 ⋆ F) m')
          (fun _ ⟨ec', ⟨⟩⟩ m' h => hJ_ec (ec', ()) m' h) ?_
        intro J2 hJ2
        wp_unfold
        refine ⟨fun _ => ?_, fun _ => hJ2 (ec1, ()) m1 ⟨ws1, hwl1, hec1, hpres1, hm1⟩⟩
        have hm1_p : (array (t := i32) prob ps ⋆ (array (t := i32) work ws1 ⋆ F)) m1 :=
          sep_cast hm1 (by ac_rfl)
        refine load32_step h4i60 hm1_p hp3 ?_
        refine wp_join_group (ts := [i64])
          (fun (ec', ()) m' => ∃ ws2 : List (BitVec 32),
            ws2.length = ws.length ∧ ec'.toNat ≤ 2 * n.toNat ∧
            (∀ k < n.toNat, ws2.getD k 0#32 = ws.getD k 0#32) ∧
            (array (t := i32) prob ps ⋆ array (t := i32) work ws2 ⋆ F) m')
          (fun _ ⟨ec', ⟨⟩⟩ m' h => hJ2 (ec', ()) m' h) ?_
        intro J3 hJ3
        wp_unfold
        refine ⟨fun _ => ?_, fun _ => hJ3 (ec1, ()) m1 ⟨ws1, hwl1, hec1, hpres1, hm1⟩⟩
        refine ⟨fun ec2 m2 => ∃ ws2 : List (BitVec 32),
            ws2.length = ws.length ∧ ec2.1.toNat ≤ 2 * n.toNat ∧
            (∀ k < n.toNat, ws2.getD k 0#32 = ws.getD k 0#32) ∧
            (array (t := i32) prob ps ⋆ array (t := i32) work ws2 ⋆ F) m2,
          X, ?_, ?_, fun _ _ _ _ h => h⟩
        · apply hPush
          refine ⟨ws1, array (t := i32) prob ps ⋆ F, sep_cast hm1 (by ac_rfl),
            hwl1 ▸ hwslen, hwl1 ▸ hwslt, hec1, fun ec2 ws2 m2 hwl2 hec2 hpr2 hm2 => ?_⟩
          exact ⟨ws2, hwl2.trans hwl1, hec2, fun k hk => (hpr2 k hk).trans (hpres1 k hk),
            sep_cast hm2 (by ac_rfl)⟩
        · rintro ⟨ec2, ⟨⟩⟩ m2 ⟨ws2, hwl2, hec2, hpres2, hm2⟩
          wp_unfold
          exact hJ3 (ec2, ()) m2 ⟨ws2, hwl2, hec2, hpres2, hm2⟩

/-- `cc_find` satisfies `findSpec`. -/
public theorem cc_find_wp (Γ : Env) :
    ∀ xs m Q X, findSpec xs m Q X → Func.wp Γ cc_find_body xs m Q X := by
  rintro ⟨parent, x, n, ⟨⟩⟩ mem Q X ⟨ws, R, F, hm, hR, hnle, hwslt, hxlt, huf, hQ⟩
  have hn60 : n.toNat < 2 ^ 60 := Nat.lt_of_le_of_lt hnle hwslt
  unfold Func.wp cc_find_body
  wp_unfold
  refine wp_loop_inv (ts := [i64, i64])
    (fun (cur, steps, ()) ml => ∃ ws' : List (BitVec 32),
      ws'.length = ws.length ∧
      (∀ k, n.toNat ≤ k → ws'.getD k 0#32 = ws.getD k 0#32) ∧
      cur.toNat < n.toNat ∧ steps.toNat ≤ n.toNat ∧
      R x.toNat cur.toNat ∧
      SoundUFRel R n.toNat ws' ∧
      (array (t := i32) parent ws' ⋆ F) ml)
    (fun (_, steps, ()) _ => n.toNat - steps.toNat)
    (fun J hJ => ?_) (fun J (cur, steps, ()) ml hi ih => ?_)
  · wp_unfold
    exact hJ (x, 0#64, ()) mem ⟨ws, rfl, fun _ _ => rfl, hxlt, Nat.zero_le _, hR.1 _, huf, hm⟩
  · rcases hi with ⟨ws', hwl, hpres, hcur, hst, hRx, huf', hml⟩
    have hcur_len : cur.toNat < ws'.length :=
      Nat.lt_of_lt_of_le hcur (hwl.symm ▸ huf'.1)
    have hp_prop := huf'.2 cur.toNat hcur
    have hp_lt : (ws'.getD cur.toNat 0#32).toNat < n.toNat := hp_prop.1
    have hp_len : (ws'.getD cur.toNat 0#32).toNat < ws'.length :=
      Nat.lt_of_lt_of_le hp_lt (hwl.symm ▸ huf'.1)
    have ha_cur : parent + cur * 4 = parent + BitVec.ofNat 64 (4 * cur.toNat) :=
      addr_mul4_eq parent cur
    dsimp only [Blocks.get_here]
    wp_unfold
    refine ⟨fun hstLtB => ?_, fun _ => hQ cur ws' ml hwl hpres hcur hRx huf' hml⟩
    have hstLt : steps.toNat < n.toNat := lt_of_ult_true hstLtB
    refine load32_step hcur_len hml ha_cur ?_
    rw [← getD0_eq_getElem ws' cur.toNat hcur_len]
    refine ⟨fun _ => hQ cur ws' ml hwl hpres hcur hRx huf' hml, fun _ => ?_⟩
    refine ⟨fun hge => hQ cur ws' ml hwl hpres hcur hRx huf' hml, fun _ => ?_⟩
    have ha_p : parent + BitVec.setWidth 64 (ws'.getD cur.toNat 0#32) * 4 =
        parent + BitVec.ofNat 64 (4 * (ws'.getD cur.toNat 0#32).toNat) := by
      rw [addr_mul4_eq, setWidth64_toNat_32]
    refine load32_step hp_len hml ha_p ?_
    rw [← getD0_eq_getElem ws' _ hp_len]
    have hgp_prop := huf'.2 (ws'.getD cur.toNat 0#32).toNat hp_lt
    refine ⟨fun hgpGeB => by
        have hgpGe := le_of_ule_true hgpGeB
        rw [setWidth64_toNat_32] at hgpGe
        exact absurd hgp_prop.1 (Nat.not_lt_of_ge hgpGe),
      fun _ => ?_⟩
    let gp := ws'.getD (ws'.getD cur.toNat 0#32).toNat 0#32
    rw [show BitVec.setWidth 32 (BitVec.setWidth 64 gp) = gp from bv64_setWidth32_roundtrip gp]
    refine store32_step gp hcur_len hml ha_cur fun hm1 => ?_
    have hRcur_gp : R cur.toNat gp.toNat := hR.2.2 _ _ _ hp_prop.2 hgp_prop.2
    have hR_x_gp : R x.toNat gp.toNat := hR.2.2 _ _ _ hRx hRcur_gp
    refine ih (BitVec.setWidth 64 gp, steps + 1, ()) _ (bv64_step_sub_lt hstLt hn60)
      ⟨ws'.set cur.toNat gp, by rw [List.length_set, hwl], ?_, ?_, bv64_step_le hstLt hn60,
        ?_, soundUF_set_bv hR huf' hcur hgp_prop.1 hRcur_gp, hm1⟩
    · intro k hk
      rw [getD0_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hcur hk))]
      exact hpres k hk
    · rw [setWidth64_toNat_32]; exact hgp_prop.1
    · rw [setWidth64_toNat_32]; exact hR_x_gp

/-- `cc_merge` satisfies `mergeSpec`. -/
public theorem cc_merge_wp (Γ : Env)
    (hFind : ∀ args m Q X, findSpec args m Q X → Γ "cc_find" [i64, i64, i64] [i64] args m Q X) :
    ∀ xs m Q X, mergeSpec xs m Q X → Func.wp Γ cc_merge_body xs m Q X := by
  rintro ⟨work, n, u, v, wlTail, ⟨⟩⟩ mem Q X
    ⟨ws, R, F, hm, hR, hn1, hn32, hw4, hwlt, hu, hv, hwl, hRuv, huf, hQ⟩
  have hn60 : n.toNat < 2 ^ 60 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left n.toNat (by decide : 0 < 4)) hw4)
      hwlt
  have hw1_le : n.toNat ≤ ws.length :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) hw4
  unfold Func.wp cc_merge_body
  wp_unfold
  refine ⟨fun ru m1 => ∃ ws1 : List (BitVec 32),
      ws1.length = ws.length ∧ ru.1.toNat < n.toNat ∧ R u.toNat ru.1.toNat ∧
      SoundUFRel R n.toNat ws1 ∧ (array (t := i32) work ws1 ⋆ F) m1,
    X, ?_, ?_, fun _ _ _ _ h => h⟩
  · exact hFind _ mem _ X ⟨ws, R, F, hm, hR, hw1_le, hwlt, hu, huf,
      fun ru ws1 m1 hwl1 _ hru hRru huf1 hm1 => ⟨ws1, hwl1, hru, hRru, huf1, hm1⟩⟩
  · rintro ⟨ru, ⟨⟩⟩ m1 ⟨ws1, hwl1, hru, hRru, huf1, hm1⟩
    wp_unfold
    refine ⟨fun rv m2 => ∃ ws2 : List (BitVec 32),
        ws2.length = ws.length ∧ rv.1.toNat < n.toNat ∧ R v.toNat rv.1.toNat ∧
        SoundUFRel R n.toNat ws2 ∧ (array (t := i32) work ws2 ⋆ F) m2,
      X, ?_, ?_, fun _ _ _ _ h => h⟩
    · exact hFind _ m1 _ X ⟨ws1, R, F, hm1, hR, hwl1 ▸ hw1_le, hwl1 ▸ hwlt, hv, huf1,
        fun rv ws2 m2 hwl2 _ hrv hRrv huf2 hm2 => ⟨ws2, hwl2.trans hwl1, hrv, hRrv, huf2, hm2⟩⟩
    · rintro ⟨rv, ⟨⟩⟩ m2 ⟨ws2, hwl2, hrv, hRrv, huf2, hm2⟩
      have hRru_rv : R ru.toNat rv.toNat :=
        hR.2.2 _ _ _ (hR.2.1 _ _ hRru) (hR.2.2 _ _ _ hRuv hRrv)
      have hRrv_ru : R rv.toNat ru.toNat := hR.2.1 _ _ hRru_rv
      have hw2_4 : 4 * n.toNat ≤ ws2.length := hwl2 ▸ hw4
      have hw2_lt : ws2.length < 2 ^ 60 := hwl2 ▸ hwlt
      have hStep : ∀ (ch pr : BitVec 64) (szVal : BitVec 32)
          (hch : ch.toNat < n.toNat) (hpr : pr.toNat < n.toNat) (hRcp : R ch.toNat pr.toNat),
          let m_ch := ch.toNat
          let m_np := n.toNat + pr.toNat
          m_ch < ws2.length ∧ m_np < ws2.length ∧
          work + ch * 4 = work + BitVec.ofNat 64 (4 * m_ch) ∧
          work + (n + pr) * 4 = work + BitVec.ofNat 64 (4 * m_np) ∧
          SoundUFRel R n.toNat ((ws2.set m_ch (BitVec.setWidth 32 pr)).set m_np szVal) := by
        intro ch pr szVal hch hpr hRcp
        have hch_l : ch.toNat < ws2.length :=
          Nat.lt_of_lt_of_le hch (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)) hw2_4)
        have hnp_l : n.toNat + pr.toNat < ws2.length :=
          Nat.lt_of_lt_of_le (one_mul_add_lt_mul (by decide) hpr) hw2_4
        refine ⟨hch_l, hnp_l, addr_mul4_eq work ch,
          addr_mul4_add work n pr (Nat.lt_trans hnp_l hw2_lt),
          soundUF_set_ge (soundUF_set_bv hR huf2 hch
            (bv64_setWidth32_toNat pr (Nat.lt_trans hpr hn32) ▸ hpr)
            (bv64_setWidth32_toNat pr (Nat.lt_trans hpr hn32) ▸ hRcp)) (Nat.le_add_right _ _)⟩
      have hTail : ∀ (ch pr : BitVec 64) (szVal wlVal : BitVec 32)
          (hch : ch.toNat < n.toNat) (hpr : pr.toNat < n.toNat) (hRcp : R ch.toNat pr.toNat)
          (hwl_lt : wlTail.toNat < n.toNat),
          3 * n.toNat + wlTail.toNat < ws2.length ∧
          work + (3 * n + wlTail) * 4 =
            work + BitVec.ofNat 64 (4 * (3 * n.toNat + wlTail.toNat)) ∧
          SoundUFRel R n.toNat
            (((ws2.set ch.toNat (BitVec.setWidth 32 pr)).set
              (n.toNat + pr.toNat) szVal).set (3 * n.toNat + wlTail.toNat) wlVal) := by
        intro ch pr szVal wlVal hch hpr hRcp hwl_lt
        have h3w_l : 3 * n.toNat + wlTail.toNat < ws2.length :=
          Nat.lt_of_lt_of_le (mul_add_lt_mul (c := 3) (d := 4) (by decide) hwl_lt) hw2_4
        refine ⟨h3w_l, addr_mul4_c_add work 3 n wlTail (by decide) (fit_mul_lt_2p60 h3w_l hw2_lt),
          soundUF_set_ge (hStep ch pr szVal hch hpr hRcp).2.2.2.2
            (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)) (Nat.le_add_right _ _))⟩
      have hnu_lt : n.toNat + ru.toNat < ws2.length := (hStep rv ru 0#32 hrv hru hRrv_ru).2.1
      have hnv_lt : n.toNat + rv.toNat < ws2.length := (hStep ru rv 0#32 hru hrv hRru_rv).2.1
      have hanu : work + (n + ru) * 4 = work + BitVec.ofNat 64 (4 * (n.toNat + ru.toNat)) :=
        (hStep rv ru 0#32 hrv hru hRrv_ru).2.2.2.1
      have hanv : work + (n + rv) * 4 = work + BitVec.ofNat 64 (4 * (n.toNat + rv.toNat)) :=
        (hStep ru rv 0#32 hru hrv hRru_rv).2.2.2.1
      wp_unfold
      refine ⟨fun _ => hQ wlTail ws2 m2 hwl2 hwl huf2 hm2, fun _ => ?_⟩
      refine load32_step hnu_lt hm2 hanu ?_
      refine load32_step hnv_lt hm2 hanv ?_
      refine wp_join_group (ts := [i64, i64, i32, i32])
        (fun (ch, pr, su', sv', ()) mJ => mJ = m2 ∧
          ch.toNat < n.toNat ∧ pr.toNat < n.toNat ∧ R ch.toNat pr.toNat)
        ?_ ?_
      · rintro _ ⟨ch, pr, su', sv', ⟨⟩⟩ mJ ⟨rfl, hch, hpr, hRcp⟩
        dsimp only [Blocks.get_here]
        wp_unfold
        have hs := hStep ch pr (su' + sv') hch hpr hRcp
        refine store32_step (BitVec.setWidth 32 pr) hs.1 hm2 hs.2.2.1 fun hm3 => ?_
        refine store32_step (su' + sv') (by rw [List.length_set]; exact hs.2.1) hm3 hs.2.2.2.1
          fun hm4 => ?_
        refine wp_join_group (ts := [i64])
          (fun (wl', ()) m' => ∃ ws3 : List (BitVec 32),
            ws3.length = ws.length ∧ wl'.toNat ≤ n.toNat ∧
            SoundUFRel R n.toNat ws3 ∧ (array (t := i32) work ws3 ⋆ F) m')
          ?_ ?_
        · rintro _ ⟨wl', ⟨⟩⟩ m' ⟨ws3, hwl3, hwl'_le, huf3, hm3'⟩
          dsimp only [Blocks.get_here]
          exact hQ wl' ws3 m' hwl3 hwl'_le huf3 hm3'
        · intro J_wl hJ_wl
          wp_unfold
          refine ⟨fun hwl_ltB => ?_, fun _ => hJ_wl (wlTail, ()) _
            ⟨_, by rw [len_set2, hwl2], hwl, hs.2.2.2.2, hm4⟩⟩
          have hwl_lt : wlTail.toNat < n.toNat := lt_of_ult_true hwl_ltB
          have ht := hTail ch pr (su' + sv') (BitVec.setWidth 32 ch) hch hpr hRcp hwl_lt
          refine store32_step (BitVec.setWidth 32 ch) (by rw [len_set2]; exact ht.1) hm4 ht.2.1
            fun hm5 => ?_
          exact hJ_wl (wlTail + 1#64, ()) _
            ⟨_, by rw [len_set3, hwl2], bv64_step_le hwl_lt hn60, ht.2.2, hm5⟩
      · intro J_swap hJ_swap
        wp_unfold
        refine ⟨fun _ => hJ_swap (rv, ru, _, _, ()) m2 ⟨rfl, hrv, hru, hRrv_ru⟩,
          fun _ => hJ_swap (ru, rv, _, _, ()) m2 ⟨rfl, hru, hrv, hRru_rv⟩⟩

/-- `cc_sig_unlink` satisfies `sigUnlinkSpec`. -/
public theorem cc_sig_unlink_wp (Γ : Env) :
    ∀ xs m Q X, sigUnlinkSpec xs m Q X → Func.wp Γ cc_sig_unlink_body xs m Q X := by
  rintro ⟨work, n, cap, u, ⟨⟩⟩ mem Q X ⟨ws, F, hm, hn1, hcap1, hfit, hwlt, hu, hQ⟩
  have hn60 : n.toNat < 2 ^ 60 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left n.toNat (by decide : 0 < 10))
      (Nat.le_trans (Nat.le_add_right _ cap.toNat) hfit)) hwlt
  have h4lt : 4 * n.toNat + u.toNat < ws.length := mul_add_lt_fit (c := 4) (by decide) hu hfit
  have h5lt : 5 * n.toNat + u.toNat < ws.length := mul_add_lt_fit (c := 5) (by decide) hu hfit
  have ha4 : work + (4 * n + u) * 4 = work + BitVec.ofNat 64 (4 * (4 * n.toNat + u.toNat)) :=
    addr_mul4_c_add work 4 n u (by decide) (fit_mul_lt_2p60 h4lt hwlt)
  have ha5 : work + (5 * n + u) * 4 = work + BitVec.ofNat 64 (4 * (5 * n.toNat + u.toNat)) :=
    addr_mul4_c_add work 5 n u (by decide) (fit_mul_lt_2p60 h5lt hwlt)
  unfold Func.wp cc_sig_unlink_body
  wp_unfold
  refine load32_step h4lt hm ha4 ?_
  refine ⟨fun _ => hQ ws mem rfl (fun _ _ => rfl) hm, fun hbLtB => ?_⟩
  let b := BitVec.setWidth 64 ws[4 * n.toNat + u.toNat]
  have hb_cap : b.toNat < cap.toNat := lt_of_ule_false hbLtB
  have h10b_lt : 10 * n.toNat + b.toNat < ws.length := ten_mul_add_lt_fit hb_cap hfit
  have ha10b : work + (10 * n + b) * 4 =
      work + BitVec.ofNat 64 (4 * (10 * n.toNat + b.toNat)) :=
    addr_mul4_c_add work 10 n b (by decide) (fit_mul_lt_2p60 h10b_lt hwlt)
  refine store32_step 4294967295#32 h4lt hm ha4 fun hm0 => ?_
  let ws0 := ws.set (4 * n.toNat + u.toNat) 4294967295#32
  have hws0L : ws0.length = ws.length := List.length_set
  have hws0Pres : ∀ k < n.toNat, ws0.getD k 0#32 = ws.getD k 0#32 := fun k hk =>
    getD0_set_ne _ _ _ _ (mul_add_ne_zero (d := 4) (by decide) hk).symm
  refine load32_step (hws0L ▸ h10b_lt) hm0 ha10b ?_
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · refine load32_step (hws0L ▸ h5lt) hm0 ha5 ?_
    refine store32_step ws0[5 * n.toNat + u.toNat] (hws0L ▸ h10b_lt) hm0 ha10b fun hm1 => ?_
    refine store32_step 4294967295#32 (by rw [List.length_set, hws0L]; exact h5lt) hm1 ha5
      fun hm2 => ?_
    refine hQ _ _ (by rw [len_set2, hws0L]) ?_ hm2
    intro k hk
    rw [getD0_set_ne _ _ _ _ (mul_add_ne_zero (d := 5) (by decide) hk).symm,
      getD0_set_ne _ _ _ _ (mul_add_ne_zero (d := 10) (by decide) hk).symm]
    exact hws0Pres k hk
  · refine wp_loop_inv (ts := [i64, i64])
      (fun (cur, steps, ()) ml => ∃ ws' : List (BitVec 32),
        ws'.length = ws.length ∧ steps.toNat ≤ n.toNat ∧
        (∀ k < n.toNat, ws'.getD k 0#32 = ws.getD k 0#32) ∧
        (array (t := i32) work ws' ⋆ F) ml)
      (fun (_, steps, ()) _ => n.toNat - steps.toNat)
      (fun J hJ => ?_) (fun J (cur, steps, ()) ml hi ih => ?_)
    · wp_unfold
      exact hJ (BitVec.setWidth 64 ws0[10 * n.toNat + b.toNat], 0#64, ()) _
        ⟨ws0, hws0L, Nat.zero_le _, hws0Pres, hm0⟩
    · rcases hi with ⟨ws', hwl, hst, hpres, hml⟩
      dsimp only [Blocks.get_here]
      refine wp_join_group (ts := [])
        (fun _ m' => ∃ ws1 : List (BitVec 32), ws1.length = ws.length ∧
          (∀ k < n.toNat, ws1.getD k 0#32 = ws.getD k 0#32) ∧
          (array (t := i32) work ws1 ⋆ F) m')
        ?_ ?_
      · rintro _ ⟨⟩ m1 ⟨ws1, hwl1, hpres1, hm1⟩
        dsimp only [Blocks.get_here]
        wp_unfold
        refine store32_step 4294967295#32 (hwl1 ▸ h5lt) hm1 ha5 fun hm2 => ?_
        refine hQ _ _ (by rw [List.length_set, hwl1]) ?_ hm2
        intro k hk
        rw [getD0_set_ne _ _ _ _ (mul_add_ne_zero (d := 5) (by decide) hk).symm]
        exact hpres1 k hk
      · intro J1 hJ1
        wp_unfold
        refine ⟨fun hcurLtB => ⟨fun hstLtB => ?_, fun _ => hJ1 () ml ⟨ws', hwl, hpres, hml⟩⟩,
          fun _ => hJ1 () ml ⟨ws', hwl, hpres, hml⟩⟩
        have hcurLt : cur.toNat < n.toNat := lt_of_ult_true hcurLtB
        have hstLt : steps.toNat < n.toNat := lt_of_ult_true hstLtB
        have h5c_lt : 5 * n.toNat + cur.toNat < ws'.length :=
          hwl.symm ▸ mul_add_lt_fit (c := 5) (by decide) hcurLt hfit
        have ha5c : work + (5 * n + cur) * 4 =
            work + BitVec.ofNat 64 (4 * (5 * n.toNat + cur.toNat)) :=
          addr_mul4_c_add work 5 n cur (by decide) (fit_mul_lt_2p60 (hwl ▸ h5c_lt) hwlt)
        refine load32_step h5c_lt hml ha5c ?_
        refine ⟨fun _ => ?_, fun _ => ih (BitVec.setWidth 64 ws'[5 * n.toNat + cur.toNat],
          steps + 1, ()) ml (bv64_step_sub_lt hstLt hn60)
          ⟨ws', hwl, bv64_step_le hstLt hn60, hpres, hml⟩⟩
        refine load32_step (hwl.symm ▸ h5lt) hml ha5 ?_
        refine store32_step (ws'[5 * n.toNat + u.toNat]'(hwl.symm ▸ h5lt)) h5c_lt hml ha5c
          fun hm1 => ?_
        refine store32_step 4294967295#32 (by rw [List.length_set, hwl]; exact h5lt) hm1 ha5
          fun hm2 => ?_
        refine hQ _ _ (by rw [len_set2, hwl]) ?_ hm2
        intro k hk
        rw [getD0_set_ne _ _ _ _ (mul_add_ne_zero (d := 5) (by decide) hk).symm,
          getD0_set_ne _ _ _ _ (mul_add_ne_zero (d := 5) (by decide) hk).symm]
        exact hpres k hk

end LeanQbe.T.Examples.GrindCheckers.CC
