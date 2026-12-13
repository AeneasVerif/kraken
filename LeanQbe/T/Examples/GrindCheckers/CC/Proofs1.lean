/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.CC.Program
public import LeanQbe.T.Examples.GrindCheckers.Common.ProofKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.BitVecBridge

/-!
# `GrindCheckers.CC.Proofs1`: WP Proofs for CC Primitives

Verifies (`<= std3`) the 6 core array/UF/unlink functions:
`cc_init_arrays`, `cc_push_use`, `cc_build_uses`, `cc_find`, `cc_merge`, and `cc_sig_unlink`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.GrindCheckers.CC

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
export Common (idx32_nat idx32_bv idx32_add_bv setWidth64_toNat_32 bv64_add1_toNat)

/-! ## 1. Pure Array, Arithmetic, & `SoundUFRel` Helpers -/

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

public theorem sep_assoc_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C) m) : (A ⋆ (B ⋆ C)) m := by fperm h

public theorem sep_assoc_l {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C)) m) : (A ⋆ B ⋆ C) m := by fperm h

private theorem one_mul_add_lt_mul {d n x : Nat} (hd : 1 < d) (hx : x < n) :
    n + x < d * n := by
  simpa only [Nat.one_mul] using mul_add_lt_mul hd hx

public theorem addr_imm_mul4 (p : BitVec 64) (k : Nat) (hk : k < 2 ^ 60) :
    p + BitVec.ofNat 64 k * 4#64 = p + BitVec.ofNat 64 (i32.bytes * k) := by
  rw [Common.addr_mul4, Common.toNat_ofNat_lt64 (Nat.lt_trans hk (by decide))]; rfl

public theorem addr_cn_add_mul4 (p : BitVec 64) (c : Nat) (n x : BitVec 64)
    (hc : c ≤ 10) (h : c * n.toNat + x.toNat < 2 ^ 60) :
    p + (BitVec.ofNat 64 c * n + x) * 4#64 =
      p + BitVec.ofNat 64 (i32.bytes * (c * n.toNat + x.toNat)) := by
  have hcn : (BitVec.ofNat 64 c * n).toNat = c * n.toNat := by
    rw [BitVec.toNat_mul, Common.toNat_ofNat_lt64 (by omega),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_trans h (by decide)))]
  rw [Common.addr_add_mul4 p (BitVec.ofNat 64 c * n) x (hcn ▸ h), hcn]; rfl

public theorem addr_node0_mul4 (p i : BitVec 64) (h : 6 + 4 * i.toNat < 2 ^ 60) :
    p + (6#64 + 4#64 * i) * 4#64 =
      p + BitVec.ofNat 64 (i32.bytes * (6 + 4 * i.toNat)) := by
  have h4i : (4#64 * i).toNat = 4 * i.toNat := by
    rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have h6 : (6#64 : BitVec 64).toNat = 6 := rfl
  rw [Common.addr_add_mul4 p 6#64 (4#64 * i) (by rw [h6, h4i]; exact h), h6, h4i]; rfl

public theorem addr_node_off_mul4 (p i : BitVec 64) (j : Nat) (hj : j ≤ 3)
    (h : 6 + 4 * i.toNat + j < 2 ^ 60) :
    p + (6#64 + 4#64 * i + BitVec.ofNat 64 j) * 4#64 =
      p + BitVec.ofNat 64 (i32.bytes * (6 + 4 * i.toNat + j)) := by
  have h6 : (6#64 : BitVec 64).toNat = 6 := rfl
  have h0 : (6#64 + 4#64 * i).toNat = 6 + 4 * i.toNat := by
    have h4i : (4#64 * i).toNat = 4 * i.toNat := by
      rw [BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    rw [Common.bv64_add_toNat 6#64 (4#64 * i) (by rw [h6, h4i]; omega), h6, h4i]
  rw [Common.addr_add_mul4 p (6#64 + 4#64 * i) (BitVec.ofNat 64 j)
    (by rw [h0, Common.toNat_ofNat_lt64 (by omega)]; exact h),
    h0, Common.toNat_ofNat_lt64 (by omega)]; rfl

public theorem addr_pair0_mul4 (p off k : BitVec 64) {offN : Nat}
    (hoff : off.toNat = offN) (h : offN + 2 * k.toNat < 2 ^ 60) :
    p + (off + 2#64 * k) * 4#64 =
      p + BitVec.ofNat 64 (i32.bytes * (offN + 2 * k.toNat)) := by
  have h2k : (2#64 * k).toNat = 2 * k.toNat := by
    rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  rw [Common.addr_add_mul4 p off (2#64 * k) (by rw [hoff, h2k]; exact h), hoff, h2k]; rfl

public theorem addr_pair1_mul4 (p off k : BitVec 64) {offN : Nat}
    (hoff : off.toNat = offN) (h : offN + 2 * k.toNat + 1 < 2 ^ 60) :
    p + (off + 2#64 * k + 1#64) * 4#64 =
      p + BitVec.ofNat 64 (i32.bytes * (offN + 2 * k.toNat + 1)) := by
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have h0 : (off + 2#64 * k).toNat = offN + 2 * k.toNat := by
    have h2k : (2#64 * k).toNat = 2 * k.toNat := by
      rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    rw [Common.bv64_add_toNat off (2#64 * k) (by rw [hoff, h2k]; omega), hoff, h2k]
  rw [Common.addr_add_mul4 p (off + 2#64 * k) 1#64 (by rw [h0, h1]; exact h), h0, h1]; rfl

/-! ## 2. WP Proofs (Primitives & Unlink) -/

/-- `cc_init_arrays` satisfies `initArraysSpec`. -/
public theorem cc_init_arrays_wp (Γ : Env) :
    ∀ xs m Q X, initArraysSpec xs m Q X → Func.wp Γ cc_init_arrays_body xs m Q X := by
  rintro ⟨work, n, cap, ⟨⟩⟩ mem Q X ⟨ws, F, hm, hn1, hcap1, hfit, hwlt, hQ⟩
  change BitVec 64 at work n cap
  unfold Func.wp cc_init_arrays_body
  c0_hstraight
  refine wp_loop_inv (ts := [i64])
    (fun (i, ()) ml => ∃ ws' : List (BitVec 32),
      ws'.length = ws.length ∧ i.toNat ≤ n.toNat ∧
      (∀ k < i.toNat, ws'.getD k 0#32 = BitVec.ofNat 32 k) ∧
      (array (t := i32) work ws' ⋆ F) ml)
    (fun (i, ()) _ => n.toNat - i.toNat)
    (fun J hJ => by
      c0_hsteps
      exact hJ (0#64, ()) mem ⟨ws, rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _),
        hm⟩)
    (fun J (i, ()) ml hi ih => ?_)
  change BitVec 64 at i
  rcases hi with ⟨ws', hwl, hile, hinit, hml⟩
  clear hm
  have hn60 : n.toNat < 2 ^ 60 := by omega
  have hfit' : 10 * n.toNat + cap.toNat ≤ ws'.length := hwl ▸ hfit
  have hwlt' : ws'.length < 2 ^ 60 := hwl ▸ hwlt
  fbranch hc hnc
  · have hi0 : i.toNat < ws'.length := by
      simpa only [Nat.zero_mul, Nat.zero_add] using mul_add_lt_fit (c := 0) (by decide) hc hfit'
    have hi1 : (i + 1).toNat = i.toNat + 1 := by wnf_omega
    have hni : n.toNat + i.toNat < ws'.length := by
      simpa only [Nat.one_mul] using mul_add_lt_fit (c := 1) (by decide) hc hfit'
    have h2ni : 2 * n.toNat + i.toNat < ws'.length := mul_add_lt_fit (c := 2) (by decide) hc hfit'
    have h4ni : 4 * n.toNat + i.toNat < ws'.length := mul_add_lt_fit (c := 4) (by decide) hc hfit'
    have h5ni : 5 * n.toNat + i.toNat < ws'.length := mul_add_lt_fit (c := 5) (by decide) hc hfit'
    c0_hstraight
    refine wp_store_array (t := i32) (i := i.toNat) i32_bytes_le_pow64
      (Common.addr_mul4 work i) hi0 hml fun m1 hm1 => ?_
    dsimp only [Arg.val] at hm1
    c0_hstraight
    refine wp_store_array (t := i32) (i := n.toNat + i.toNat) i32_bytes_le_pow64
      (Common.addr_add_mul4 work n i (Nat.lt_trans hni hwlt'))
      (by simp only [List.length_set]; exact hni) hm1 fun m2 hm2 => ?_
    dsimp only [Arg.val] at hm2
    c0_hstraight
    refine wp_store_array (t := i32) (i := 2 * n.toNat + i.toNat) i32_bytes_le_pow64
      (addr_cn_add_mul4 work 2 n i (by decide) (Nat.lt_trans h2ni hwlt'))
      (by simp only [List.length_set]; exact h2ni) hm2 fun m3 hm3 => ?_
    dsimp only [Arg.val] at hm3
    c0_hstraight
    refine wp_store_array (t := i32) (i := 4 * n.toNat + i.toNat) i32_bytes_le_pow64
      (addr_cn_add_mul4 work 4 n i (by decide) (Nat.lt_trans h4ni hwlt'))
      (by simp only [List.length_set]; exact h4ni) hm3 fun m4 hm4 => ?_
    dsimp only [Arg.val] at hm4
    c0_hstraight
    refine wp_store_array (t := i32) (i := 5 * n.toNat + i.toNat) i32_bytes_le_pow64
      (addr_cn_add_mul4 work 5 n i (by decide) (Nat.lt_trans h5ni hwlt'))
      (by simp only [List.length_set]; exact h5ni) hm4 fun m5 hm5 => ?_
    dsimp only [Arg.val] at hm5
    c0_hsteps
    refine ih (i + 1, ()) m5 (bv64_step_sub_lt hc hn60)
      ⟨_, by simp only [List.length_set, hwl], hi1 ▸ hc, ?_, hm5⟩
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
  · have hiEq : i.toNat = n.toNat := Nat.le_antisymm hile hnc
    have hinitN : ∀ k < n.toNat, ws'.getD k 0#32 = BitVec.ofNat 32 k := hiEq ▸ hinit
    have hcap60 : cap.toNat < 2 ^ 60 := by omega
    c0_hstraight
    refine wp_loop_inv (ts := [i64])
      (fun (j, ()) ml2 => ∃ ws2 : List (BitVec 32),
        ws2.length = ws.length ∧ j.toNat ≤ cap.toNat ∧
        (∀ k < n.toNat, ws2.getD k 0#32 = BitVec.ofNat 32 k) ∧
        (array (t := i32) work ws2 ⋆ F) ml2)
      (fun (j, ()) _ => cap.toNat - j.toNat)
      (fun J2 hJ2 => by
        c0_hsteps; exact hJ2 (0#64, ()) ml ⟨ws', hwl, Nat.zero_le _, hinitN, hml⟩)
      (fun J2 (j, ()) ml2 hj ih2 => ?_)
    change BitVec 64 at j
    rcases hj with ⟨ws2, hwl2, hjle, hinit2, hml2⟩
    clear hml
    have hfit2 : 10 * n.toNat + cap.toNat ≤ ws2.length := hwl2 ▸ hfit
    have hwlt2 : ws2.length < 2 ^ 60 := hwl2 ▸ hwlt
    fbranch hjLt _hjGe
    · have h10nj : 10 * n.toNat + j.toNat < ws2.length := ten_mul_add_lt_fit hjLt hfit2
      c0_hstraight
      refine wp_store_array (t := i32) (i := 10 * n.toNat + j.toNat) i32_bytes_le_pow64
        (addr_cn_add_mul4 work 10 n j (by decide) (Nat.lt_trans h10nj hwlt2))
        h10nj hml2 fun m3 hm3 => ?_
      dsimp only [Arg.val] at hm3
      c0_hsteps
      refine ih2 (j + 1, ()) m3 (bv64_step_sub_lt hjLt hcap60)
        ⟨ws2.set (10 * n.toNat + j.toNat) 4294967295#32,
          by rw [List.length_set, hwl2], bv64_step_le hjLt hcap60, ?_, hm3⟩
      intro k hk
      rw [getD0_set_ne _ _ _ _ (mul_add_ne_zero (d := 10) (by decide) hk).symm]
      exact hinit2 k hk
    · c0_hsteps; exact hQ ws2 ml2 hwl2 hinit2 hml2

/-- `cc_push_use` satisfies `pushUseSpec`. -/
public theorem cc_push_use_wp (Γ : Env) :
    ∀ xs m Q X, pushUseSpec xs m Q X → Func.wp Γ cc_push_use_body xs m Q X := by
  rintro ⟨work, n, child, pnode, edgeCnt, ⟨⟩⟩ mem Q X ⟨ws, F, hm, hwlen, hwlt, hec, hQ⟩
  change BitVec 64 at work n child pnode edgeCnt
  unfold Func.wp cc_push_use_body
  have hn60 : n.toNat < 2 ^ 60 := by omega
  fbranch hch _hchGe
  · fbranch hecLtRaw _hecGeRaw
    · have hecLt : edgeCnt.toNat < 2 * n.toNat := by wnf_omega
      have hec1 : (edgeCnt + 1#64).toNat ≤ 2 * n.toNat := by wnf_omega
      have h6ec : 6 * n.toNat + edgeCnt.toNat < ws.length := by omega
      have h8ec : 8 * n.toNat + edgeCnt.toNat < ws.length := by omega
      have h2ch : 2 * n.toNat + child.toNat < ws.length := by omega
      c0_hstraight
      refine wp_store_array (t := i32) (i := 6 * n.toNat + edgeCnt.toNat) i32_bytes_le_pow64
        (addr_cn_add_mul4 work 6 n edgeCnt (by decide) (Nat.lt_trans h6ec hwlt))
        h6ec hm fun m1 hm1 => ?_
      dsimp only [Arg.val] at hm1
      let ws1 := ws.set (6 * n.toNat + edgeCnt.toNat) (BitVec.setWidth 32 pnode)
      have h2lt : 2 * n.toNat + child.toNat < ws1.length := by rw [List.length_set]; exact h2ch
      c0_hstraight
      refine wp_load_array (t := i32) (i := 2 * n.toNat + child.toNat) i32_bytes_le_pow64
        (addr_cn_add_mul4 work 2 n child (by decide) (Nat.lt_trans h2ch hwlt))
        h2lt hm1 ?_
      refine wp_store_array (t := i32) (i := 8 * n.toNat + edgeCnt.toNat) i32_bytes_le_pow64
        (addr_cn_add_mul4 work 8 n edgeCnt (by decide) (Nat.lt_trans h8ec hwlt))
        (by rw [List.length_set]; exact h8ec) hm1 fun m2 hm2 => ?_
      dsimp only [Arg.val] at hm2
      c0_hstraight
      refine wp_store_array (t := i32) (i := 2 * n.toNat + child.toNat) i32_bytes_le_pow64
        (addr_cn_add_mul4 work 2 n child (by decide) (Nat.lt_trans h2ch hwlt))
        (by simp only [List.length_set]; exact h2ch) hm2 fun m3 hm3 => ?_
      dsimp only [Arg.val] at hm3
      c0_hsteps
      refine hQ (edgeCnt + 1#64)
        ((ws1.set (8 * n.toNat + edgeCnt.toNat) (ws1[2 * n.toNat + child.toNat]'h2lt)).set
          (2 * n.toNat + child.toNat) (BitVec.setWidth 32 edgeCnt))
        m3 (by rw [len_set3]) hec1 ?_ hm3
      intro k hk
      rw [getD0_set_ne _ _ _ _ (mul_add_ne_zero (d := 2) (by decide) hk).symm,
        getD0_set_ne _ _ _ _ (mul_add_ne_zero (d := 8) (by decide) hk).symm,
        getD0_set_ne _ _ _ _ (mul_add_ne_zero (d := 6) (by decide) hk).symm]
    · c0_hsteps; exact hQ edgeCnt ws mem rfl hec (fun _ _ => rfl) hm
  · c0_hsteps; exact hQ edgeCnt ws mem rfl hec (fun _ _ => rfl) hm

/-- `cc_build_uses` satisfies `buildUsesSpec`. -/
public theorem cc_build_uses_wp (Γ : Env)
    (hPush : ∀ args m Q X,
      pushUseSpec args m Q X → Γ "cc_push_use" [i64, i64, i64, i64, i64] [i64] args m Q X) :
    ∀ xs m Q X, buildUsesSpec xs m Q X → Func.wp Γ cc_build_uses_body xs m Q X := by
  rintro ⟨prob, work, n, ⟨⟩⟩ mem Q X ⟨ps, ws, F, hm, hpslen, hpslt, hwslen, hwslt, hQ⟩
  change BitVec 64 at prob work n
  have hn60 : n.toNat < 2 ^ 60 := by omega
  unfold Func.wp cc_build_uses_body
  c0_hstraight
  refine wp_loop_inv (ts := [i64, i64])
    (fun (edgeCnt, i, ()) ml => ∃ ws' : List (BitVec 32),
      ws'.length = ws.length ∧ i.toNat ≤ n.toNat ∧ edgeCnt.toNat ≤ 2 * n.toNat ∧
      (∀ k < n.toNat, ws'.getD k 0#32 = ws.getD k 0#32) ∧
      (array (t := i32) prob ps ⋆ array (t := i32) work ws' ⋆ F) ml)
    (fun (_, i, ()) _ => n.toNat - i.toNat)
    (fun J hJ => by
      c0_hsteps
      exact hJ (0#64, 0#64, ()) mem ⟨ws, rfl, Nat.zero_le _, Nat.zero_le _, fun _ _ => rfl, hm⟩)
    (fun J (edgeCnt, i, ()) ml hi ih => ?_)
  change BitVec 64 at edgeCnt i
  rcases hi with ⟨ws', hwl, hile, hec, hpres, hml⟩
  clear hm
  fbranch hiLt hiGe
  · have h4i0 : 6 + 4 * i.toNat < ps.length := lt_6_4_add_of_le hiLt hpslen 0 (by decide)
    have h4i2 : 6 + 4 * i.toNat + 2 < ps.length := lt_6_4_add_of_le hiLt hpslen 2 (by decide)
    have h4i3 : 6 + 4 * i.toNat + 3 < ps.length := lt_6_4_add_of_le hiLt hpslen 3 (by decide)
    c0_hstraight
    refine wp_load_array (t := i32) (i := 6 + 4 * i.toNat) i32_bytes_le_pow64
      (addr_node0_mul4 prob i (Nat.lt_trans h4i0 hpslt)) h4i0 (by fperm hml) ?_
    c0_hstraight
    fjoin_tup (fun (ec : Tup Val [i64]) m' => ∃ ws1 : List (BitVec 32),
      ws1.length = ws.length ∧ ec.1.toNat ≤ 2 * n.toNat ∧
      (∀ k < n.toNat, ws1.getD k 0#32 = ws.getD k 0#32) ∧
      (array (t := i32) prob ps ⋆ array (t := i32) work ws1 ⋆ F) m')
    · rintro ⟨ec', ⟨⟩⟩ m' ⟨ws1, hwl1, hec1, hpres1, hm1⟩
      c0_hsteps
      exact ih (ec', i + 1, ()) m' (bv64_step_sub_lt hiLt hn60)
        ⟨ws1, hwl1, bv64_step_le hiLt hn60, hec1, hpres1, hm1⟩
    · intro ⟨J_ec, ⟨⟩⟩ hJ_ec
      fbranch _htagGe1 _htag0
      · c0_hstraight
        refine wp_load_array (t := i32) (i := 6 + 4 * i.toNat + 2) i32_bytes_le_pow64
          (addr_node_off_mul4 prob i 2 (by decide) (Nat.lt_trans h4i2 hpslt))
          h4i2 (by fperm hml) ?_
        c0_hstraight
        apply wp_call_of_spec
        apply hPush
        refine ⟨ws', array (t := i32) prob ps ⋆ F, by fperm hml,
          hwl ▸ hwslen, hwl ▸ hwslt, hec, fun ec1 ws1 m1 hwl1 hec1 hpr1 hm1 => ?_⟩
        clear hml
        c0_hstraight
        fjoin_tup (fun (ec : Tup Val [i64]) m' => ∃ ws2 : List (BitVec 32),
          ws2.length = ws.length ∧ ec.1.toNat ≤ 2 * n.toNat ∧
          (∀ k < n.toNat, ws2.getD k 0#32 = ws.getD k 0#32) ∧
          (array (t := i32) prob ps ⋆ array (t := i32) work ws2 ⋆ F) m')
        · rintro ⟨ec', ⟨⟩⟩ m' h; c0_hsteps; exact hJ_ec (ec', ()) m' h
        · intro ⟨J2, ⟨⟩⟩ hJ2
          have hpres1 : ∀ k < n.toNat, ws1.getD k 0#32 = ws.getD k 0#32 :=
            fun k hk => (hpr1 k hk).trans (hpres k hk)
          have hwl1' : ws1.length = ws.length := hwl1.trans hwl
          fbranch _htag2 _htagNe2
          · c0_hstraight
            refine wp_load_array (t := i32) (i := 6 + 4 * i.toNat + 3) i32_bytes_le_pow64
              (addr_node_off_mul4 prob i 3 (by decide) (Nat.lt_trans h4i3 hpslt))
              h4i3 (by fperm hm1) ?_
            c0_hstraight
            fjoin_tup (fun (ec : Tup Val [i64]) m' => ∃ ws2 : List (BitVec 32),
              ws2.length = ws.length ∧ ec.1.toNat ≤ 2 * n.toNat ∧
              (∀ k < n.toNat, ws2.getD k 0#32 = ws.getD k 0#32) ∧
              (array (t := i32) prob ps ⋆ array (t := i32) work ws2 ⋆ F) m')
            · rintro ⟨ec', ⟨⟩⟩ m' h; c0_hsteps; exact hJ2 (ec', ()) m' h
            · intro ⟨J3, ⟨⟩⟩ hJ3
              fbranch hT hF
              · c0_hstraight
                apply wp_call_of_spec
                apply hPush
                refine ⟨ws1, array (t := i32) prob ps ⋆ F, by fperm hm1,
                  hwl1' ▸ hwslen, hwl1' ▸ hwslt, hec1,
                  fun ec2 ws2 m2 hwl2 hec2 hpr2 hm2 => ?_⟩
                c0_hsteps
                exact hJ3 (ec2, ()) m2 ⟨ws2, hwl2.trans hwl1', hec2,
                  fun k hk => (hpr2 k hk).trans (hpres1 k hk), by fperm hm2⟩
              · c0_hsteps
                exact hJ3 (ec1, ()) m1 ⟨ws1, hwl1', hec1, hpres1, by fperm hm1⟩
          · c0_hsteps
            exact hJ2 (ec1, ()) m1 ⟨ws1, hwl1', hec1, hpres1, by fperm hm1⟩
      · c0_hsteps; exact hJ_ec (edgeCnt, ()) ml ⟨ws', hwl, hec, hpres, hml⟩
  · c0_hsteps; exact hQ ws' ml hwl hpres hml

/-- `cc_find` satisfies `findSpec`. -/
public theorem cc_find_wp (Γ : Env) :
    ∀ xs m Q X, findSpec xs m Q X → Func.wp Γ cc_find_body xs m Q X := by
  rintro ⟨parent, x, n, ⟨⟩⟩ mem Q X ⟨ws, R, F, hm, hR, hnle, hwslt, hxlt, huf, hQ⟩
  change BitVec 64 at parent x n
  have hn60 : n.toNat < 2 ^ 60 := Nat.lt_of_le_of_lt hnle hwslt
  unfold Func.wp cc_find_body
  c0_hstraight
  refine wp_loop_inv (ts := [i64, i64])
    (fun (cur, steps, ()) ml => ∃ ws' : List (BitVec 32),
      ws'.length = ws.length ∧
      (∀ k, n.toNat ≤ k → ws'.getD k 0#32 = ws.getD k 0#32) ∧
      cur.toNat < n.toNat ∧ steps.toNat ≤ n.toNat ∧
      R x.toNat cur.toNat ∧ SoundUFRel R n.toNat ws' ∧
      (array (t := i32) parent ws' ⋆ F) ml)
    (fun (_, steps, ()) _ => n.toNat - steps.toNat)
    (fun J hJ => by
      c0_hsteps
      exact hJ (x, 0#64, ()) mem ⟨ws, rfl, fun _ _ => rfl, hxlt, Nat.zero_le _, hR.1 _, huf, hm⟩)
    (fun J (cur, steps, ()) ml hi ih => ?_)
  change BitVec 64 at cur steps
  rcases hi with ⟨ws', hwl, hpres, hcur, hst, hRx, huf', hml⟩
  clear hm
  have hwslt' : ws'.length < 2 ^ 60 := hwl ▸ hwslt
  have hcur_len : cur.toNat < ws'.length := Nat.lt_of_lt_of_le hcur (hwl.symm ▸ huf'.1)
  have hp_prop := huf'.2 cur.toNat hcur
  have hp_lt : (ws'[cur.toNat]'hcur_len).toNat < n.toNat := by
    rw [← getD0_eq_getElem ws' cur.toNat hcur_len]; exact hp_prop.1
  have hp_len : (ws'[cur.toNat]'hcur_len).toNat < ws'.length :=
    Nat.lt_of_lt_of_le hp_lt (hwl.symm ▸ huf'.1)
  have hgp_prop : (ws'[(ws'[cur.toNat]'hcur_len).toNat]'hp_len).toNat < n.toNat ∧
      R (ws'.getD cur.toNat 0#32).toNat (ws'.getD (ws'.getD cur.toNat 0#32).toNat 0#32).toNat := by
    have h := huf'.2 (ws'.getD cur.toNat 0#32).toNat hp_prop.1
    refine ⟨?_, h.2⟩
    simpa only [getD0_eq_getElem ws' cur.toNat hcur_len, getD0_eq_getElem ws' _ hp_len] using h.1
  fbranch hstLt _hstGe
  · c0_hstraight
    refine wp_load_array (t := i32) (i := cur.toNat) i32_bytes_le_pow64
      (Common.addr_mul4 parent cur) hcur_len hml ?_
    fbranch _hpEq _hpNe
    · c0_hsteps; exact hQ cur ws' ml hwl hpres hcur hRx huf' hml
    fbranch hpGeN _hpLtN
    · exfalso; rw [setWidth64_toNat_32] at hpGeN; exact Nat.not_lt_of_ge hpGeN hp_lt
    have hp_sw : (BitVec.setWidth 64 (ws'[cur.toNat]'hcur_len)).toNat =
        (ws'[cur.toNat]'hcur_len).toNat := setWidth64_toNat_32 _
    c0_hstraight
    refine wp_load_array (t := i32) (i := (ws'[cur.toNat]'hcur_len).toNat) i32_bytes_le_pow64
      (by
        dsimp only [Arg.val]
        show parent + BitVec.setWidth 64 (ws'[cur.toNat]'hcur_len) * 4#64 = _
        rw [Common.addr_mul4, hp_sw]; rfl) hp_len hml ?_
    fbranch hgpGeN _hgpLtN
    · exfalso; rw [setWidth64_toNat_32] at hgpGeN; exact Nat.not_lt_of_ge hgpGeN hgp_prop.1
    c0_hstraight
    refine wp_store_array (t := i32) (i := cur.toNat) i32_bytes_le_pow64
      (Common.addr_mul4 parent cur) hcur_len hml fun m1 hm1 => ?_
    dsimp only [Arg.val] at hm1
    c0_hsteps
    let gp := ws'.getD (ws'.getD cur.toNat 0#32).toNat 0#32
    have hgp_lt : gp.toNat < n.toNat := (huf'.2 _ hp_prop.1).1
    have hgp_eq :
        BitVec.setWidth 32 (BitVec.setWidth 64 (ws'[(ws'[cur.toNat]'hcur_len).toNat]'hp_len)) =
          gp := by
      dsimp only [gp]
      simp only [getD0_eq_getElem ws' cur.toNat hcur_len, getD0_eq_getElem ws' _ hp_len,
        bv64_setWidth32_roundtrip]
    have hRcur_gp : R cur.toNat gp.toNat := hR.2.2 _ _ _ hp_prop.2 hgp_prop.2
    have hR_x_gp : R x.toNat gp.toNat := hR.2.2 _ _ _ hRx hRcur_gp
    rw [hgp_eq] at hm1
    refine ih (BitVec.setWidth 64 (ws'[(ws'[cur.toNat]'hcur_len).toNat]'hp_len), steps + 1, ()) m1
      (bv64_step_sub_lt hstLt hn60)
      ⟨ws'.set cur.toNat gp, by rw [List.length_set, hwl], ?_, ?_,
        bv64_step_le hstLt hn60, ?_,
        soundUF_set_bv hR huf' hcur hgp_lt hRcur_gp, hm1⟩
    · intro k hk
      rw [getD0_set_ne _ _ _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hcur hk))]
      exact hpres k hk
    · simpa only [setWidth64_toNat_32] using hgp_prop.1
    · simpa only [setWidth64_toNat_32, gp, getD0_eq_getElem ws' cur.toNat hcur_len,
        getD0_eq_getElem ws' _ hp_len] using hR_x_gp
  · c0_hsteps; exact hQ cur ws' ml hwl hpres hcur hRx huf' hml

/-- `cc_merge` satisfies `mergeSpec`. -/
public theorem cc_merge_wp (Γ : Env)
    (hFind : ∀ args m Q X, findSpec args m Q X → Γ "cc_find" [i64, i64, i64] [i64] args m Q X) :
    ∀ xs m Q X, mergeSpec xs m Q X → Func.wp Γ cc_merge_body xs m Q X := by
  rintro ⟨work, n, u, v, wlTail, ⟨⟩⟩ mem Q X
    ⟨ws, R, F, hm, hR, hn1, hn32, hw4, hwlt, hu, hv, hwl, hRuv, huf, hQ⟩
  change BitVec 64 at work n u v wlTail
  have hn60 : n.toNat < 2 ^ 60 := by omega
  have hw1_le : n.toNat ≤ ws.length := by omega
  unfold Func.wp cc_merge_body
  c0_hstraight
  apply wp_call_of_spec
  apply hFind
  dsimp only [findSpec, vals, Tup.map, Arg.val]
  refine ⟨ws, R, F, hm, hR, hw1_le, hwlt, hu, huf,
    fun ru ws1 m1 hwl1 _ hru hRru huf1 hm1 => ?_⟩
  clear hm
  c0_hstraight
  apply wp_call_of_spec
  apply hFind
  dsimp only [findSpec, vals, Tup.map, Arg.val]
  refine ⟨ws1, R, F, hm1, hR, hwl1 ▸ hw1_le, hwl1 ▸ hwlt, hv, huf1,
    fun rv ws2 m2 hwl2' _ hrv hRrv huf2 hm2 => ?_⟩
  clear hm1
  have hwl2 : ws2.length = ws.length := hwl2'.trans hwl1
  have hRru_rv : R ru.toNat rv.toNat := hR.2.2 _ _ _ (hR.2.1 _ _ hRru) (hR.2.2 _ _ _ hRuv hRrv)
  have hRrv_ru : R rv.toNat ru.toNat := hR.2.1 _ _ hRru_rv
  have hw2_4 : 4 * n.toNat ≤ ws2.length := hwl2 ▸ hw4
  have hw2_lt : ws2.length < 2 ^ 60 := hwl2 ▸ hwlt
  have hnu_lt : n.toNat + ru.toNat < ws2.length := by omega
  have hnv_lt : n.toNat + rv.toNat < ws2.length := by omega
  fbranch _hruEq _hruNe
  · c0_hsteps; exact hQ wlTail ws2 m2 hwl2 hwl huf2 hm2
  c0_hstraight
  refine wp_load_array (t := i32) (i := n.toNat + ru.toNat) i32_bytes_le_pow64
    (Common.addr_add_mul4 work n ru (Nat.lt_trans hnu_lt hw2_lt)) hnu_lt hm2 ?_
  c0_hstraight
  refine wp_load_array (t := i32) (i := n.toNat + rv.toNat) i32_bytes_le_pow64
    (Common.addr_add_mul4 work n rv (Nat.lt_trans hnv_lt hw2_lt)) hnv_lt hm2 ?_
  c0_hstraight
  fjoin_tup (fun (st : Tup Val [i64, i64, i32, i32]) mJ => mJ = m2 ∧
    st.1.toNat < n.toNat ∧ st.2.1.toNat < n.toNat ∧ R st.1.toNat st.2.1.toNat)
  · rintro ⟨ch, pr, su', sv', ⟨⟩⟩ mJ ⟨hmJ, hch, hpr, hRcp⟩; subst mJ
    change BitVec 64 at ch pr
    change BitVec 32 at su' sv'
    dsimp only at hch hpr hRcp
    have hch_lt : ch.toNat < ws2.length := Nat.lt_of_lt_of_le hch (by omega)
    have hnpr_lt : n.toNat + pr.toNat < ws2.length := by omega
    have huf_step : SoundUFRel R n.toNat
        ((ws2.set ch.toNat (BitVec.setWidth 32 pr)).set (n.toNat + pr.toNat) (su' + sv')) :=
      soundUF_set_ge (soundUF_set_bv hR huf2 hch
        (bv64_setWidth32_toNat pr (Nat.lt_trans hpr hn32) ▸ hpr)
        (bv64_setWidth32_toNat pr (Nat.lt_trans hpr hn32) ▸ hRcp)) (Nat.le_add_right _ _)
    c0_hstraight
    refine wp_store_array (t := i32) (i := ch.toNat) i32_bytes_le_pow64
      (Common.addr_mul4 work ch) hch_lt hm2 fun m3 hm3 => ?_
    dsimp only [Arg.val] at hm3
    c0_hstraight
    refine wp_store_array (t := i32) (i := n.toNat + pr.toNat) i32_bytes_le_pow64
      (Common.addr_add_mul4 work n pr (Nat.lt_trans hnpr_lt hw2_lt))
      (by rw [List.length_set]; exact hnpr_lt) hm3 fun m4 hm4 => ?_
    dsimp only [Arg.val] at hm4
    c0_hstraight
    fjoin_tup (fun (wl : Tup Val [i64]) m' => ∃ ws3 : List (BitVec 32),
      ws3.length = ws.length ∧ wl.1.toNat ≤ n.toNat ∧
      SoundUFRel R n.toNat ws3 ∧ (array (t := i32) work ws3 ⋆ F) m')
    · rintro ⟨wl', ⟨⟩⟩ m' ⟨ws3, hwl3, hwl'_le, huf3, hm3'⟩
      c0_hsteps; exact hQ wl' ws3 m' hwl3 hwl'_le huf3 hm3'
    · intro ⟨J_wl, ⟨⟩⟩ hJ_wl
      fbranch hwl_lt _hwl_ge
      · have h3wl : 3 * n.toNat + wlTail.toNat < ws2.length := by omega
        c0_hstraight
        refine wp_store_array (t := i32) (i := 3 * n.toNat + wlTail.toNat) i32_bytes_le_pow64
          (addr_cn_add_mul4 work 3 n wlTail (by decide) (Nat.lt_trans h3wl hw2_lt))
          (by simp only [List.length_set]; exact h3wl) hm4 fun m5 hm5 => ?_
        dsimp only [Arg.val] at hm5
        c0_hsteps
        exact hJ_wl (wlTail + 1, ()) m5 ⟨_, by simp only [List.length_set, hwl2],
          bv64_step_le hwl_lt hn60, soundUF_set_ge huf_step (by omega), hm5⟩
      · c0_hsteps
        exact hJ_wl (wlTail, ()) m4 ⟨_, by simp only [List.length_set, hwl2], hwl, huf_step, hm4⟩
  · intro ⟨J_swap, ⟨⟩⟩ hJ_swap
    fbranch _hsuGt _hsuLe
    · c0_hsteps; exact hJ_swap _ m2 ⟨rfl, hrv, hru, hRrv_ru⟩
    · c0_hsteps; exact hJ_swap _ m2 ⟨rfl, hru, hrv, hRru_rv⟩

/-- `cc_sig_unlink` satisfies `sigUnlinkSpec`. -/
public theorem cc_sig_unlink_wp (Γ : Env) :
    ∀ xs m Q X, sigUnlinkSpec xs m Q X → Func.wp Γ cc_sig_unlink_body xs m Q X := by
  rintro ⟨work, n, cap, u, ⟨⟩⟩ mem Q X ⟨ws, F, hm, hn1, hcap1, hfit, hwlt, hu, hQ⟩
  change BitVec 64 at work n cap u
  have hn60 : n.toNat < 2 ^ 60 := by omega
  unfold Func.wp cc_sig_unlink_body
  have h4u : 4 * n.toNat + u.toNat < ws.length := mul_add_lt_fit (c := 4) (by decide) hu hfit
  have h5u : 5 * n.toNat + u.toNat < ws.length := mul_add_lt_fit (c := 5) (by decide) hu hfit
  c0_hstraight
  refine wp_load_array (t := i32) (i := 4 * n.toNat + u.toNat) i32_bytes_le_pow64
    (addr_cn_add_mul4 work 4 n u (by decide) (Nat.lt_trans h4u hwlt)) h4u hm ?_
  fbranch _hbGe hbLt
  · c0_hsteps; exact hQ ws mem rfl (fun _ _ => rfl) hm
  let b := BitVec.setWidth 64 (ws[4 * n.toNat + u.toNat]'h4u)
  have hb_lt : b.toNat < cap.toNat := hbLt
  have h10b : 10 * n.toNat + b.toNat < ws.length := ten_mul_add_lt_fit hb_lt hfit
  c0_hstraight
  refine wp_store_array (t := i32) (i := 4 * n.toNat + u.toNat) i32_bytes_le_pow64
    (addr_cn_add_mul4 work 4 n u (by decide) (Nat.lt_trans h4u hwlt)) h4u hm fun m0 hm0 => ?_
  dsimp only [Arg.val] at hm0
  let ws0 := ws.set (4 * n.toNat + u.toNat) 4294967295#32
  have hws0L : ws0.length = ws.length := List.length_set
  have hws0Pres : ∀ k < n.toNat, ws0.getD k 0#32 = ws.getD k 0#32 := fun k hk =>
    getD0_set_ne _ _ _ _ (mul_add_ne_zero (d := 4) (by decide) hk).symm
  c0_hstraight
  refine wp_load_array (t := i32) (i := 10 * n.toNat + b.toNat) i32_bytes_le_pow64
    (addr_cn_add_mul4 work 10 n b (by decide) (Nat.lt_trans h10b hwlt))
    (hws0L ▸ h10b) hm0 ?_
  fbranch _hcurEq _hcurNe
  · c0_hstraight
    refine wp_load_array (t := i32) (i := 5 * n.toNat + u.toNat) i32_bytes_le_pow64
      (addr_cn_add_mul4 work 5 n u (by decide) (Nat.lt_trans h5u hwlt))
      (hws0L ▸ h5u) hm0 ?_
    refine wp_store_array (t := i32) (i := 10 * n.toNat + b.toNat) i32_bytes_le_pow64
      (addr_cn_add_mul4 work 10 n b (by decide) (Nat.lt_trans h10b hwlt))
      (hws0L ▸ h10b) hm0 fun m1 hm1 => ?_
    dsimp only [Arg.val] at hm1
    c0_hstraight
    refine wp_store_array (t := i32) (i := 5 * n.toNat + u.toNat) i32_bytes_le_pow64
      (addr_cn_add_mul4 work 5 n u (by decide) (Nat.lt_trans h5u hwlt))
      (by simp only [List.length_set]; exact hws0L ▸ h5u) hm1 fun m2 hm2 => ?_
    dsimp only [Arg.val] at hm2
    c0_hsteps
    refine hQ _ m2 (by simp only [List.length_set]) ?_ hm2
    intro k hk
    rw [getD0_set_ne _ _ _ _ (mul_add_ne_zero (d := 5) (by decide) hk).symm,
      getD0_set_ne _ _ _ _ (mul_add_ne_zero (d := 10) (by decide) hk).symm,
      getD0_set_ne _ _ _ _ (mul_add_ne_zero (d := 4) (by decide) hk).symm]
  c0_hstraight
  refine wp_loop_inv (ts := [i64, i64])
    (fun (cur, steps, ()) ml => ∃ ws' : List (BitVec 32),
      ws'.length = ws.length ∧ steps.toNat ≤ n.toNat ∧
      (∀ k < n.toNat, ws'.getD k 0#32 = ws.getD k 0#32) ∧
      (array (t := i32) work ws' ⋆ F) ml)
    (fun (_, steps, ()) _ => n.toNat - steps.toNat)
    (fun J hJ => by
      c0_hsteps; exact hJ (_, 0#64, ()) m0 ⟨ws0, hws0L, Nat.zero_le _, hws0Pres, hm0⟩)
    (fun J (cur, steps, ()) ml hi ih => ?_)
  change BitVec 64 at cur steps
  rcases hi with ⟨ws', hwl, hst, hpres, hml⟩
  have hfit' : 10 * n.toNat + cap.toNat ≤ ws'.length := hwl ▸ hfit
  have hwlt' : ws'.length < 2 ^ 60 := hwl ▸ hwlt
  c0_hstraight
  fjoin_tup (fun (_ : Tup Val []) m' => ∃ ws1 : List (BitVec 32), ws1.length = ws.length ∧
    (∀ k < n.toNat, ws1.getD k 0#32 = ws.getD k 0#32) ∧
    (array (t := i32) work ws1 ⋆ F) m')
  · rintro _ m1 ⟨ws1, hwl1, hpres1, hm1⟩
    have hfit1 : 10 * n.toNat + cap.toNat ≤ ws1.length := hwl1 ▸ hfit
    have hwlt1 : ws1.length < 2 ^ 60 := hwl1 ▸ hwlt
    have h5u1 : 5 * n.toNat + u.toNat < ws1.length := mul_add_lt_fit (c := 5) (by decide) hu hfit1
    c0_hstraight
    refine wp_store_array (t := i32) (i := 5 * n.toNat + u.toNat) i32_bytes_le_pow64
      (addr_cn_add_mul4 work 5 n u (by decide) (Nat.lt_trans h5u1 hwlt1))
      h5u1 hm1 fun m2 hm2 => ?_
    dsimp only [Arg.val] at hm2
    c0_hsteps
    refine hQ _ m2 (by simp only [List.length_set, hwl1]) ?_ hm2
    intro k hk
    rw [getD0_set_ne _ _ _ _ (mul_add_ne_zero (d := 5) (by decide) hk).symm]
    exact hpres1 k hk
  · intro ⟨J1, ⟨⟩⟩ hJ1
    fbranch hcurLt _hcurGe
    · fbranch hstLt _hstGe
      · have h5cur : 5 * n.toNat + cur.toNat < ws'.length :=
          mul_add_lt_fit (c := 5) (by decide) hcurLt hfit'
        have h5u' : 5 * n.toNat + u.toNat < ws'.length :=
          mul_add_lt_fit (c := 5) (by decide) hu hfit'
        c0_hstraight
        refine wp_load_array (t := i32) (i := 5 * n.toNat + cur.toNat) i32_bytes_le_pow64
          (addr_cn_add_mul4 work 5 n cur (by decide) (Nat.lt_trans h5cur hwlt'))
          h5cur hml ?_
        fbranch _hnxtEq _hnxtNe
        · c0_hstraight
          refine wp_load_array (t := i32) (i := 5 * n.toNat + u.toNat) i32_bytes_le_pow64
            (addr_cn_add_mul4 work 5 n u (by decide) (Nat.lt_trans h5u' hwlt'))
            h5u' hml ?_
          refine wp_store_array (t := i32) (i := 5 * n.toNat + cur.toNat) i32_bytes_le_pow64
            (addr_cn_add_mul4 work 5 n cur (by decide) (Nat.lt_trans h5cur hwlt'))
            h5cur hml fun m1 hm1 => ?_
          dsimp only [Arg.val] at hm1
          c0_hstraight
          refine wp_store_array (t := i32) (i := 5 * n.toNat + u.toNat) i32_bytes_le_pow64
            (addr_cn_add_mul4 work 5 n u (by decide) (Nat.lt_trans h5u' hwlt'))
            (by rw [List.length_set]; exact h5u') hm1 fun m2 hm2 => ?_
          dsimp only [Arg.val] at hm2
          c0_hsteps
          refine hQ _ m2 (by simp only [List.length_set, hwl]) ?_ hm2
          intro k hk
          rw [getD0_set_ne _ _ _ _ (mul_add_ne_zero (d := 5) (by decide) hk).symm,
            getD0_set_ne _ _ _ _ (mul_add_ne_zero (d := 5) (by decide) hk).symm]
          exact hpres k hk
        · c0_hsteps
          exact ih (_, steps + 1, ()) ml (bv64_step_sub_lt hstLt hn60)
            ⟨ws', hwl, bv64_step_le hstLt hn60, hpres, hml⟩
      · c0_hsteps; exact hJ1 () ml ⟨ws', hwl, hpres, hml⟩
    · c0_hsteps; exact hJ1 () ml ⟨ws', hwl, hpres, hml⟩

end LeanQbe.T.Examples.GrindCheckers.CC
