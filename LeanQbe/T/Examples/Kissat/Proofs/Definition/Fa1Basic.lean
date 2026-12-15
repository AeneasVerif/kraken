/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.Arith

/-!
# Shared Pure Helpers for `Proofs.Definition` DFa1 (`Proofs.Definition.Fa1Basic`)

Pure BitVec, arithmetic, index-calculation, and `FidK6BufOk` preservation lemmas shared
across the DFa1 FrameCalc proofs (`0` `Proof.*` imports, `0` `Src.*` imports, `0` `public section`,
`set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 0. Pure `Nat` & Scratch-Region Micro-Kit -/

private theorem n_eq_of_lt_succ {a b : Nat} (h1 : a < b + 1) (h2 : ¬ a < b) : a = b :=
  Nat.le_antisymm (Nat.le_of_lt_succ h1) (Nat.le_of_not_lt h2)
private theorem n_lt_of_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem n_div2_lt {l n : Nat} (h : l < 2 * n) : l / 2 < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm 2 n ▸ h)
private theorem n_mul2_lt {v n : Nat} (h : v < n) : 2 * v < 2 * n :=
  Nat.mul_lt_mul_of_pos_left h (by decide)
private theorem n_mul2_le {a b : Nat} (h : a ≤ b) : 2 * a ≤ 2 * b := Nat.mul_le_mul_left 2 h
private theorem n_mul2_div2 (v : Nat) : (2 * v) / 2 = v := Nat.mul_div_right v (by decide)
private theorem n_mul2_add1_div2 (v : Nat) : (2 * v + 1) / 2 = v := by
  have h := Nat.add_mul_div_left 1 v (by decide : 0 < 2)
  rw [Nat.add_comm, show 1 / 2 = 0 from rfl, Nat.zero_add] at h; exact h
private theorem n_mod2_cases (x : Nat) : x % 2 = 0 ∨ x % 2 = 1 :=
  match x % 2, Nat.mod_lt x (by decide : 0 < 2) with
  | 0, _ => Or.inl rfl | 1, _ => Or.inr rfl
  | n + 2, hlt => absurd hlt (Nat.not_lt.mpr (Nat.le_add_left 2 n))
private theorem n_eq_mul2_or {l v : Nat} (h : l / 2 = v) : l = 2 * v ∨ l = 2 * v + 1 := by
  have hd := (Nat.div_add_mod l 2).symm; rw [h] at hd
  rcases n_mod2_cases l with hm | hm <;> rw [hm] at hd
  · exact Or.inl (hd.trans (Nat.add_zero _))
  · exact Or.inr hd
private theorem k_mul1 {a b : Nat} (h : a < b) : a < 1 * b := (Nat.one_mul b).symm ▸ h
private theorem k_hdr_lt {i mv acap len : Nat} (hfit : 4224 + 47 * mv + acap ≤ len)
    (hi : decide (i < 4224) = true) : i < len :=
  Nat.lt_of_lt_of_le (of_decide_eq_true hi)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hfit))
private theorem k_hdr_ne_reg {i a b : Nat} (hi : i < 4224) : i ≠ 4224 + a + b :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
private theorem k_reg_lt_reg (k1 c1 k2 : Nat) {mv x y : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x < 4224 + k2 * mv + y := by
  have h1 : (k1 + c1) * mv ≤ k2 * mv := Nat.mul_le_mul_right mv (of_decide_eq_true hk)
  rw [Nat.add_mul] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _)
    (Nat.le_trans (Nat.add_assoc 4224 (k1 * mv) (c1 * mv) ▸ Nat.add_le_add_left h1 4224)
      (Nat.le_add_right _ _))
private theorem k_reg_lt_base (k1 c1 k2 : Nat) {mv x : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x < 4224 + k2 * mv := by
  have h1 : (k1 + c1) * mv ≤ k2 * mv := Nat.mul_le_mul_right mv (of_decide_eq_true hk)
  rw [Nat.add_mul] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _)
    (Nat.add_assoc 4224 (k1 * mv) (c1 * mv) ▸ Nat.add_le_add_left h1 4224)
private theorem k_reg_ge_base (k1 k2 : Nat) {mv x : Nat} (hk : decide (k1 ≤ k2) = true) :
    4224 + k1 * mv ≤ 4224 + k2 * mv + x :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right mv (of_decide_eq_true hk)) 4224)
    (Nat.le_add_right _ _)
private theorem k_reg_lt_len (k c : Nat) {mv x acap len : Nat} (hx : x < c * mv)
    (hfit : 4224 + 47 * mv + acap ≤ len) (hk : decide (k + c ≤ 47) = true) :
    4224 + k * mv + x < len := Nat.lt_of_lt_of_le (k_reg_lt_reg k c 47 hx hk) hfit
private theorem k_ar_lt_len {mv x acap len : Nat} (hx : x < acap)
    (hfit : 4224 + 47 * mv + acap ≤ len) : 4224 + 47 * mv + x < len :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _) hfit
private theorem k_reg_ne_lo (k1 c1 k2 : Nat) {mv x y : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x ≠ 4224 + k2 * mv + y :=
  Nat.ne_of_lt (k_reg_lt_reg k1 c1 k2 hx hk)
private theorem k_reg_ne_hi (k1 c1 k2 : Nat) {mv x y : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k2 * mv + y ≠ 4224 + k1 * mv + x :=
  (k_reg_ne_lo k1 c1 k2 hx hk).symm
private theorem k_reg0_lt_reg (k2 : Nat) {mv x y : Nat} (hx : x < mv)
    (hk : decide (1 ≤ k2) = true) : 4224 + x < 4224 + k2 * mv + y := by
  have h1 := k_reg_lt_reg 0 1 k2 (y := y) (k_mul1 hx) hk
  rwa [Nat.zero_mul, Nat.add_zero] at h1
private theorem k_reg1_lt_reg (k2 : Nat) {mv x y : Nat} (hx : x < mv)
    (hk : decide (2 ≤ k2) = true) : 4224 + mv + x < 4224 + k2 * mv + y := by
  have h1 := k_reg_lt_reg 1 1 k2 (y := y) (k_mul1 hx) hk
  rwa [Nat.one_mul] at h1
private theorem k_reg_same_ne {a x y : Nat} (h : x ≠ y) : a + x ≠ a + y :=
  fun heq => h (Nat.add_left_cancel heq)
private theorem k_ge4224 {a b : Nat} : 4224 ≤ 4224 + a + b :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
private theorem dk6_off_add_lt_of_end {scr : List (BitVec 32)} {cid off k : Nat}
    (hend : dk6End scr cid ≤ off) (hk : k < dk6Sz scr cid) : dk6Off scr cid + k < off := by
  unfold dk6End at hend; split at hend
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.le_trans (Nat.le_add_right _ _) hend)
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hend
private theorem dk6_off_sz_add_lt_of_end {scr : List (BitVec 32)} {cid off j : Nat}
    (hend : dk6End scr cid ≤ off) (hlrn : dk6IsLrn scr cid) (hj : j < dk6Aux scr cid) :
    dk6Off scr cid + dk6Sz scr cid + j < off := by
  unfold dk6End at hend; split at hend
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hend
  · exact absurd hlrn ‹_›

/-! ## 1. `fidK6MaxV` BitVec 64 Equivalence -/

public theorem fidK6MaxV_bv64_eq {cap : Nat} (hlt : cap < 2 ^ 64) :
    let cap64 := BitVec.ofNat 64 cap
    let r64 : BitVec 64 :=
      if cap64 < 16384#64 then 0#64
      else if 524288#64 ≤ cap64 then 8192#64
      else
        let raw := ((cap64 - 4224#64) / 64#64) &&& 0xFFFFFFFFFFFFFFC0#64
        if raw < 256#64 then 256#64 else if 8192#64 < raw then 8192#64 else raw
    r64 = BitVec.ofNat 64 (fidK6MaxV cap) := by
  grind [fidK6MaxV]

/-! ## 2. BitVec & Arithmetic Helpers -/

private theorem n_xor1_eq (l : Nat) : l ^^^ 1 = l + 1 - 2 * (l % 2) := by
  have hd := (Nat.div_add_mod l 2).symm; generalize hq : l / 2 = q at hd
  rcases n_mod2_cases l with hm | hm <;> rw [hm] at hd ⊢
  · rw [show 2 * 0 = 0 from rfl, Nat.sub_zero, hd, Nat.add_zero]
    exact Nat.eq_of_testBit_eq fun i => by
      rw [Nat.testBit_xor]; cases i
      · simp [Nat.testBit_zero]
      · simp [Nat.testBit_succ, n_mul2_add1_div2]
  · rw [hd, show 2 * 1 = 2 from rfl, Nat.add_assoc, Nat.add_sub_cancel]
    exact Nat.eq_of_testBit_eq fun i => by
      rw [Nat.testBit_xor]; cases i
      · simp [Nat.testBit_zero]
      · simp [Nat.testBit_succ, n_mul2_add1_div2]
private theorem n_xor1_div2 (l : Nat) : (l ^^^ 1) / 2 = l / 2 := by
  have hd := (Nat.div_add_mod l 2).symm; rw [n_xor1_eq]; generalize hq : l / 2 = q at hd ⊢
  rcases n_mod2_cases l with hm | hm <;> rw [hm] at hd ⊢
  · rw [show 2 * 0 = 0 from rfl, Nat.sub_zero, hd, Nat.add_zero]; exact n_mul2_add1_div2 q
  · rw [hd, show 2 * 1 = 2 from rfl, Nat.add_assoc, Nat.add_sub_cancel]; exact n_mul2_div2 q
private theorem n_xor1_lt {l n : Nat} (h : l < 2 * n) : l ^^^ 1 < 2 * n := by
  have hd := n_div2_lt h
  rcases n_eq_mul2_or (n_xor1_div2 l) with heq | heq
  · rw [heq]; exact n_mul2_lt hd
  · rw [heq]; have h2 : 2 * (l / 2 + 1) ≤ 2 * n := n_mul2_le hd
    rw [Nat.mul_add, Nat.mul_one] at h2
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) h2
public theorem fa1_bv32_lshr1 (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 := by
  change (x >>> (1 : Nat)).toNat = x.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
public theorem fa1_bv32_shl1 {x : BitVec 32} (hx : 2 * x.toNat < 2 ^ 32) :
    (x <<< 1#32).toNat = 2 * x.toNat := by
  change (x <<< (1 : Nat)).toNat = 2 * x.toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt hx]
public theorem fa1_bv32_shl2 {x : BitVec 32} (hx : 4 * x.toNat < 2 ^ 32) :
    (x <<< 2#32).toNat = 4 * x.toNat := by
  change (x <<< (2 : Nat)).toNat = 4 * x.toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt hx]
public theorem fa1_bv32_shl1_or1 {x : BitVec 32} (hx : 2 * x.toNat + 1 < 2 ^ 32) :
    ((x <<< 1#32) ||| 1#32).toNat = 2 * x.toNat + 1 := by
  rw [BitVec.toNat_or, fa1_bv32_shl1 (Nat.lt_of_le_of_lt (Nat.le_succ _) hx),
    show (1#32 : BitVec 32).toNat = 1 from rfl]
  exact (Nat.two_pow_add_eq_or_of_lt (i := 1) (by decide) x.toNat).symm
public theorem fa1_bv32_xor1_toNat (l : BitVec 32) :
    (l ^^^ 1#32).toNat = l.toNat + 1 - 2 * (l.toNat % 2) := by
  rw [BitVec.toNat_xor, show (1#32 : BitVec 32).toNat = 1 from rfl]; exact n_xor1_eq l.toNat
public theorem fa1_bv32_xor1_lt {n : Nat} (l : BitVec 32) (hl : l.toNat < 2 * n) :
    (l ^^^ 1#32).toNat < 2 * n := by
  rw [fa1_bv32_xor1_toNat, ← n_xor1_eq l.toNat]; exact n_xor1_lt hl
public theorem fa1_bv32_add1 {x : BitVec 32} (hx : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]
public theorem fa1_bv32_sub1 {x : BitVec 32} (hx : 0 < x.toNat) :
    (x - 1#32).toNat = x.toNat - 1 := by
  have h1 : (2 ^ 32 - 1) + x.toNat = x.toNat - 1 + 2 ^ 32 := by
    rw [Nat.add_comm, ← Nat.add_sub_assoc (by decide : 1 ≤ 2 ^ 32),
      Nat.sub_add_comm (Nat.succ_le_of_lt hx)]
  rw [BitVec.toNat_sub, show (1#32 : BitVec 32).toNat = 1 from rfl]
  change ((2 ^ 32 - 1) + x.toNat) % 2 ^ 32 = x.toNat - 1
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.isLt)]
public theorem fa1_k6_off_add (mv : BitVec 32) {k : Nat} (x : BitVec 32)
    (hmv : mv.toNat ≤ 8192) (hk : k ≤ 47) (hx : x.toNat < 2 ^ 30) :
    (4224#32 + BitVec.ofNat 32 k * mv + x).toNat = 4224 + k * mv.toNat + x.toNat := by
  have hkm : k * mv.toNat ≤ 47 * 8192 := Nat.mul_le_mul hk hmv
  have hmul : (BitVec.ofNat 32 k * mv).toNat = k * mv.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hkm (by decide))]
  have hbase : (4224#32 + BitVec.ofNat 32 k * mv).toNat = 4224 + k * mv.toNat := by
    rw [BitVec.toNat_add, hmul, show (4224#32 : BitVec 32).toNat = 4224 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hkm 4224) (by decide))]
  rw [BitVec.toNat_add, hbase, Nat.mod_eq_of_lt
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (Nat.add_le_add_left hkm 4224) hx) (by decide))]

/-! ## 3. Pure `DefK6Inv` Congruence, Pigeonhole, Watch, Assign, & Backtrack Lemmas -/

public theorem fa1_nat_xor1_eq (l : Nat) : l ^^^ 1 = l + 1 - 2 * (l % 2) := n_xor1_eq l
public theorem fa1_nat_xor1_inv (l : Nat) : (l ^^^ 1) ^^^ 1 = l :=
  Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_xor, Nat.testBit_xor, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
public theorem fa1_nat_xor1_div2 (l : Nat) : (l ^^^ 1) / 2 = l / 2 := n_xor1_div2 l
public theorem fa1_nat_xor1_lt {l n : Nat} (h : l < 2 * n) : l ^^^ 1 < 2 * n := n_xor1_lt h
private theorem n_eq_or_xor1 {l a : Nat} (h : l / 2 = a / 2) : l = a ∨ l = a ^^^ 1 := by
  rw [fa1_nat_xor1_eq]
  have ha := (Nat.div_add_mod a 2).symm; generalize hq : a / 2 = q at h ha
  rcases n_eq_mul2_or h with rfl | rfl <;>
    (rcases n_mod2_cases a with hm | hm <;> rw [hm] at ha ⊢)
  · exact Or.inl (ha.trans (Nat.add_zero _)).symm
  · exact Or.inr (by
      rw [ha, show 2 * 1 = 2 from rfl, Nat.add_assoc]; exact (Nat.add_sub_cancel _ 2).symm)
  · exact Or.inr (by rw [ha, Nat.add_zero, show 2 * 0 = 0 from rfl, Nat.sub_zero])
  · exact Or.inl ha.symm
private theorem fa1_evalLitVal_xor1 (β : Nat → Bool) (l : Nat) :
    Ref.evalLitVal β (l ^^^ 1) = !Ref.evalLitVal β l := by
  have hmod : (l ^^^ 1) % 2 = 1 - l % 2 := by
    have hd := (Nat.div_add_mod l 2).symm; rw [fa1_nat_xor1_eq]
    rcases n_mod2_cases l with hm | hm <;> rw [hm] at hd ⊢
    · rw [show 2 * 0 = 0 from rfl, Nat.sub_zero, hd, Nat.add_zero, Nat.add_comm,
        Nat.add_mul_mod_self_left]
    · rw [hd, show 2 * 1 = 2 from rfl, Nat.add_assoc, Nat.add_sub_cancel, Nat.mul_mod_right]
  simp only [Ref.evalLitVal, Ref.litVar, Ref.litSign, fa1_nat_xor1_div2, hmod]
  cases β (l / 2) <;> rcases n_mod2_cases l with h | h <;> simp [h]

public theorem fa1_nodup_lt_length_le :
    ∀ {n : Nat} {L : List Nat}, L.Nodup → (∀ x ∈ L, x < n) → L.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, hlt => absurd (hlt x (List.mem_cons_self ..)) (Nat.not_lt_zero _)
  | n + 1, L, hnd, hlt => by
    let L' := L.filter (· != n)
    have hnd' : L'.Nodup := hnd.filter _
    have hlt' : ∀ x ∈ L', x < n := fun x hx => by
      have ⟨hm, hne⟩ := List.mem_filter.mp hx
      exact n_lt_of_lt_succ_ne (hlt x hm) (bne_iff_ne.mp hne)
    have ih := fa1_nodup_lt_length_le hnd' hlt'
    have hcnt : (L.filter (· == n)).length ≤ 1 := by
      clear ih hlt' hnd' L' hlt
      induction L with
      | nil => simp
      | cons a tl ihL =>
        rw [List.nodup_cons] at hnd
        by_cases ha : a = n
        · subst ha
          have h0 : (tl.filter (· == a)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro x hx; simp only [beq_iff_eq]; exact fun h => hnd.1 (h ▸ hx)
          simp [h0]
        · simp [ha, ihL hnd.2]
    have hsum : L.length = (L.filter (· == n)).length + L'.length := by
      clear ih hcnt hlt' hnd' hlt hnd
      induction L with
      | nil => simp [L']
      | cons a tl ihL =>
        by_cases ha : a = n <;> simp [L', ha] at ihL ⊢
        · rw [ihL, Nat.add_right_comm]
        · rw [ihL, Nat.add_assoc]
    rw [hsum, Nat.add_comm]; exact Nat.add_le_add ih hcnt

public theorem fa1_nodup_range_map {f : Nat → Nat} :
    ∀ {n : Nat}, (∀ i j, i < j → j < n → f i ≠ f j) → ((List.range n).map f).Nodup
  | 0, _ => by simp
  | n + 1, hinj => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨fa1_nodup_range_map fun i j hij hj => hinj i j hij (Nat.lt_succ_of_lt hj),
      by simp, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb
    rcases List.mem_map.mp ha with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    exact hinj i n hi (Nat.lt_succ_self n)

public theorem dk6_te_lt_nv_of_unass {scr : List (BitVec 32)} {k : Nat} {lit : Nat}
    (htr : DefK6TrailOkAt scr k)
    (hlit : lit < 2 * (scr[fkhNv]?.getD 0#32).toNat)
    (hun : scr[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + lit]?.getD 0#32 = 0#32) :
    (scr[fkhTrlEnd]?.getD 0#32).toNat < (scr[fkhNv]?.getD 0#32).toNat := by
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nv := (scr[fkhNv]?.getD 0#32).toNat
  let te := (scr[fkhTrlEnd]?.getD 0#32).toNat
  let vs := (List.range te).map fun i => (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2
  have hvs_nd : vs.Nodup :=
    fa1_nodup_range_map fun i j hij hj => (htr.2.2.2.2.2.2.1 i j hij hj).1
  have hnotmem : lit / 2 ∉ vs := by
    intro hm
    rcases List.mem_map.mp hm with ⟨i, hi, heq⟩
    rw [List.mem_range] at hi
    exact ((htr.2.2.2.2.1 lit hlit).mpr ⟨i, hi, heq⟩) hun
  have hnd : (lit / 2 :: vs).Nodup := List.nodup_cons.mpr ⟨hnotmem, hvs_nd⟩
  have hlt : ∀ x ∈ lit / 2 :: vs, x < nv := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact n_div2_lt hlit
    · rcases List.mem_map.mp hm with ⟨i, hi, rfl⟩
      exact n_div2_lt (htr.2.2.2.2.2.1 i (List.mem_range.mp hi)).1
  have hle := fa1_nodup_lt_length_le hnd hlt
  simp only [List.length_cons, List.length_map, List.length_range, vs] at hle
  exact hle

public theorem dk6_clauses_congr {scr scr' : List (BitVec 32)}
    (hmv : scr'[fkhMaxV]? = scr[fkhMaxV]?)
    (hnv : scr'[fkhNv]? = scr[fkhNv]?)
    (hnc : scr'[fkhNc]? = scr[fkhNc]?)
    (honc : scr'[fkhOrigNc]? = scr[fkhOrigNc]?)
    (halen : scr'[fkhAlen]? = scr[fkhAlen]?)
    (hcl : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
      scr'[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scr[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? ∧
      scr'[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scr[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? ∧
      scr'[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scr[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]?)
    (har : ∀ k < (scr[fkhAlen]?.getD 0#32).toNat,
      scr'[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + k]? =
        scr[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + k]?)
    (hc : DefK6ClausesOk scr) : DefK6ClausesOk scr' := by
  have hmv' : (scr'[fkhMaxV]?.getD 0#32).toNat = (scr[fkhMaxV]?.getD 0#32).toNat := by rw [hmv]
  have hnv' : (scr'[fkhNv]?.getD 0#32).toNat = (scr[fkhNv]?.getD 0#32).toNat := by rw [hnv]
  have hnc' : (scr'[fkhNc]?.getD 0#32).toNat = (scr[fkhNc]?.getD 0#32).toNat := by rw [hnc]
  have honc' : (scr'[fkhOrigNc]?.getD 0#32).toNat = (scr[fkhOrigNc]?.getD 0#32).toNat := by
    rw [honc]
  have halen' : (scr'[fkhAlen]?.getD 0#32).toNat = (scr[fkhAlen]?.getD 0#32).toNat := by rw [halen]
  have hoff : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, dk6Off scr' cid = dk6Off scr cid :=
    fun cid h => by dsimp only [dk6Off]; rw [hmv', (hcl cid h).1]
  have hmeta : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, dk6Meta scr' cid = dk6Meta scr cid :=
    fun cid h => by dsimp only [dk6Meta]; rw [hmv', (hcl cid h).2.1]
  have hsz : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, dk6Sz scr' cid = dk6Sz scr cid :=
    fun cid h => by dsimp only [dk6Sz]; rw [hmeta cid h]
  have haux : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, dk6Aux scr' cid = dk6Aux scr cid :=
    fun cid h => by dsimp only [dk6Aux]; rw [hmv', (hcl cid h).2.2]
  have hend : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, dk6End scr' cid = dk6End scr cid :=
    fun cid h => by dsimp only [dk6End]; rw [hoff cid h, hsz cid h, hmeta cid h, haux cid h]
  have hlit : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scr cid,
      dk6Lit scr' cid k = dk6Lit scr cid k := fun cid h k hk => by
    dsimp only [dk6Lit]; rw [hmv', hoff cid h, Nat.add_assoc]
    exact congrArg (fun o => (o.getD 0#32).toNat)
      (har _ (dk6_off_add_lt_of_end (hc.2.2.1 cid h).1 hk))
  have hant : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, dk6IsLrn scr cid →
      ∀ j < dk6Aux scr cid, dk6Ant scr' cid j = dk6Ant scr cid j := fun cid h hlrn j hj => by
    dsimp only [dk6Ant]; rw [hmv', hoff cid h, hsz cid h, Nat.add_assoc, Nat.add_assoc]
    exact congrArg (fun o => (o.getD 0#32).toNat)
      (har _ (Nat.add_assoc _ _ _ ▸ dk6_off_sz_add_lt_of_end (hc.2.2.1 cid h).1 hlrn hj))
  have hsat : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, ∀ β,
      dk6Sat β scr' cid ↔ dk6Sat β scr cid := fun cid h β => by
    simp only [dk6Sat, hsz cid h]
    exact exists_congr fun k => and_congr_right fun hk => by rw [hlit cid h k hk]
  dsimp only [DefK6ClausesOk]; rw [hmv', hnv', hnc', honc', halen']
  refine ⟨hc.1, hc.2.1, fun cid h => ?_, fun c1 c2 h12 h2 => ?_⟩
  · have hci := hc.2.2.1 cid h; rw [hend cid h, hsz cid h]
    refine ⟨hci.1, fun k hk => by rw [hlit cid h k hk]; exact hci.2.1 k hk,
      by simp only [dk6IsLrn, hmeta cid h]; exact hci.2.2.1, fun hlrn' => ?_⟩
    have hlrn : dk6IsLrn scr cid := by simpa only [dk6IsLrn, hmeta cid h] using hlrn'
    rw [haux cid h]
    refine ⟨fun j hj => by rw [hant cid h hlrn j hj]; exact (hci.2.2.2 hlrn).1 j hj, fun β hβ => ?_⟩
    rw [hsat cid h]; apply (hci.2.2.2 hlrn).2 β; intro j hj
    have hlt := (hci.2.2.2 hlrn).1 j hj; have := hβ j hj
    rwa [hant cid h hlrn j hj, hsat _ (Nat.lt_trans hlt h)] at this
  · rw [hend c1 (Nat.lt_trans h12 h2), hoff c2 h2]; exact hc.2.2.2 c1 c2 h12 h2

public theorem dk6_units_congr {scr scr' : List (BitVec 32)}
    (hmv : scr'[fkhMaxV]? = scr[fkhMaxV]?)
    (hnc : (scr[fkhNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat)
    (hnu : scr'[fkhNunits]? = scr[fkhNunits]?)
    (huni : ∀ ui < (scr[fkhNunits]?.getD 0#32).toNat,
      scr'[4224 + 41 * (scr[fkhMaxV]?.getD 0#32).toNat + ui]? =
        scr[4224 + 41 * (scr[fkhMaxV]?.getD 0#32).toNat + ui]?)
    (hmeta : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
      (scr'[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]?.getD 0#32 &&& 0xFFFF#32) =
        (scr[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]?.getD 0#32 &&& 0xFFFF#32))
    (hu : DefK6UnitsOk scr) : DefK6UnitsOk scr' := by
  have hmv' : (scr'[fkhMaxV]?.getD 0#32).toNat = (scr[fkhMaxV]?.getD 0#32).toNat := by rw [hmv]
  have hnu' : (scr'[fkhNunits]?.getD 0#32).toNat = (scr[fkhNunits]?.getD 0#32).toNat := by rw [hnu]
  dsimp only [DefK6UnitsOk]; rw [hmv', hnu']
  refine ⟨hu.1, fun ui hui => ?_⟩
  rw [huni ui hui]; have ⟨hlt, hsz⟩ := hu.2 ui hui
  refine ⟨Nat.lt_of_lt_of_le hlt hnc, ?_⟩
  dsimp only [dk6Sz, dk6Meta]; rw [hmv', hmeta _ hlt]; exact hsz

public theorem dk6_wchain_congr {scr scr' : List (BitVec 32)} {mv : Nat}
    {head : BitVec 32} {ws : List Nat}
    (hwn : ∀ w ∈ ws, scr'[4224 + 13 * mv + w]? = scr[4224 + 13 * mv + w]?)
    (hc : DefK6WChain scr mv head ws) : DefK6WChain scr' mv head ws := by
  induction hc with
  | nil => exact .nil
  | cons hw hrest ih =>
    refine .cons hw ?_
    rw [hwn _ (List.mem_cons_self ..)]
    exact ih fun w hw' => hwn w (List.mem_cons_of_mem _ hw')

public theorem dk6_watches_congr {scr scr' : List (BitVec 32)} {chains : List (List Nat)}
    (hmv : scr'[fkhMaxV]? = scr[fkhMaxV]?)
    (hnv : scr'[fkhNv]? = scr[fkhNv]?)
    (hnc : (scr[fkhNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat)
    (hwh : ∀ l < 2 * (scr[fkhNv]?.getD 0#32).toNat,
      scr'[4224 + 11 * (scr[fkhMaxV]?.getD 0#32).toNat + l]? =
        scr[4224 + 11 * (scr[fkhMaxV]?.getD 0#32).toNat + l]? ∧
      scr'[4224 + 45 * (scr[fkhMaxV]?.getD 0#32).toNat + l]? =
        scr[4224 + 45 * (scr[fkhMaxV]?.getD 0#32).toNat + l]?)
    (hwn : ∀ w < 2 * (scr[fkhNc]?.getD 0#32).toNat,
      scr'[4224 + 13 * (scr[fkhMaxV]?.getD 0#32).toNat + w]? =
        scr[4224 + 13 * (scr[fkhMaxV]?.getD 0#32).toNat + w]? ∧
      scr'[4224 + 21 * (scr[fkhMaxV]?.getD 0#32).toNat + w]? =
        scr[4224 + 21 * (scr[fkhMaxV]?.getD 0#32).toNat + w]?)
    (hcl : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
      dk6Sz scr' cid = dk6Sz scr cid ∧
      (2 ≤ dk6Sz scr cid →
        dk6Lit scr' cid 0 = dk6Lit scr cid 0 ∧ dk6Lit scr' cid 1 = dk6Lit scr cid 1))
    (hw : DefK6WatchesOkWith scr chains) : DefK6WatchesOkWith scr' chains := by
  have hmv' : (scr'[fkhMaxV]?.getD 0#32).toNat = (scr[fkhMaxV]?.getD 0#32).toNat := by rw [hmv]
  have hnv' : (scr'[fkhNv]?.getD 0#32).toNat = (scr[fkhNv]?.getD 0#32).toNat := by rw [hnv]
  dsimp only [DefK6WatchesOkWith]; rw [hmv', hnv']
  refine ⟨hw.1, hw.2.1, fun l hl => ?_, fun l hl w hmem => ?_,
    fun l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne hdiv => ?_⟩
  · have ⟨hch, htl⟩ := hw.2.2.1 l hl; rw [(hwh l hl).1, (hwh l hl).2]
    exact ⟨dk6_wchain_congr (fun w hmem => (hwn w (hw.2.2.2.1 l hl w hmem).1).1) hch, htl⟩
  · have hw' := hw.2.2.2.1 l hl w hmem
    have ⟨hsz, hlits⟩ := hcl (w / 2) (n_div2_lt hw'.1); have ⟨hl0, hl1⟩ := hlits hw'.2.1
    rw [hsz, hl0, hl1, (hwn w hw'.1).2]
    exact ⟨Nat.lt_of_lt_of_le hw'.1 (n_mul2_le hnc), hw'.2.1, hw'.2.2.1, hw'.2.2.2⟩
  · have hw1' := hw.2.2.2.1 l1 hl1 w1 hw1
    have ⟨_, hlits⟩ := hcl (w1 / 2) (n_div2_lt hw1'.1); have ⟨hl0, hl1'⟩ := hlits hw1'.2.1
    rw [hl0, hl1']; exact hw.2.2.2.2 l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne hdiv

public theorem dk6_trail_congr {scr scr' : List (BitVec 32)} {k : Nat}
    (hmv : scr'[fkhMaxV]? = scr[fkhMaxV]?)
    (hnv : scr'[fkhNv]? = scr[fkhNv]?)
    (hnc : (scr[fkhNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat)
    (hlvl : scr'[fkhLvl]? = scr[fkhLvl]?)
    (hte : scr'[fkhTrlEnd]? = scr[fkhTrlEnd]?)
    (hinc : scr'[fkhIncons]? = scr[fkhIncons]?)
    (hvar : ∀ v < (scr[fkhNv]?.getD 0#32).toNat,
      scr'[4224 + v]? = scr[4224 + v]? ∧
      scr'[4224 + (scr[fkhMaxV]?.getD 0#32).toNat + v]? =
        scr[4224 + (scr[fkhMaxV]?.getD 0#32).toNat + v]?)
    (htrl : ∀ i < (scr[fkhTrlEnd]?.getD 0#32).toNat,
      scr'[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat + i]? =
        scr[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat + i]?)
    (hval : ∀ l < 2 * (scr[fkhNv]?.getD 0#32).toNat,
      scr'[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]? =
        scr[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]?)
    (hcl : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
      dk6Sz scr' cid = dk6Sz scr cid ∧
      (∀ j < dk6Sz scr cid, ∃ j' < dk6Sz scr cid, dk6Lit scr' cid j = dk6Lit scr cid j') ∧
      (∀ l, (∃ m < dk6Sz scr cid, dk6Lit scr cid m = l) →
        ∃ m' < dk6Sz scr' cid, dk6Lit scr' cid m' = l))
    (ht : DefK6TrailOkAt scr k) : DefK6TrailOkAt scr' k := by
  have hmv' : (scr'[fkhMaxV]?.getD 0#32).toNat = (scr[fkhMaxV]?.getD 0#32).toNat := by rw [hmv]
  have hnv' : (scr'[fkhNv]?.getD 0#32).toNat = (scr[fkhNv]?.getD 0#32).toNat := by rw [hnv]
  have hlvl' : (scr'[fkhLvl]?.getD 0#32).toNat = (scr[fkhLvl]?.getD 0#32).toNat := by rw [hlvl]
  have hte' : (scr'[fkhTrlEnd]?.getD 0#32).toNat = (scr[fkhTrlEnd]?.getD 0#32).toNat := by rw [hte]
  have hinc' : scr'[fkhIncons]?.getD 0xFFFFFFFF#32 = scr[fkhIncons]?.getD 0xFFFFFFFF#32 := by
    rw [hinc]
  dsimp only [DefK6TrailOkAt]; rw [hmv', hnv', hlvl', hte', hinc']
  refine ⟨ht.1, ht.2.1, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun i hi => ?_,
    fun i j hij hj => ?_, fun v hv => ?_, fun i j hji hi => ?_, fun i hi => ?_, fun hne => ?_⟩
  · rw [hval l hl]; exact ht.2.2.1 l hl
  · rw [hval l hl, hval (l ^^^ 1) (fa1_nat_xor1_lt hl)]; exact ht.2.2.2.1 l hl
  · rw [hval l hl]
    exact (ht.2.2.2.2.1 l hl).trans (exists_congr fun i => and_congr_right fun hi => by
      rw [htrl i hi])
  · rw [htrl i hi]; have hi0 := ht.2.2.2.2.2.1 i hi; have hl0 := hi0.1
    rw [hval _ hl0, hval _ (fa1_nat_xor1_lt hl0), (hvar _ (n_div2_lt hl0)).1]; exact hi0
  · rw [htrl i (Nat.lt_trans hij hj), htrl j hj]
    have hli := (ht.2.2.2.2.2.1 i (Nat.lt_trans hij hj)).1; have hlj := (ht.2.2.2.2.2.1 j hj).1
    rw [(hvar _ (n_div2_lt hli)).1, (hvar _ (n_div2_lt hlj)).1]; exact ht.2.2.2.2.2.2.1 i j hij hj
  · rw [hval (2 * v) (n_mul2_lt hv), (hvar v hv).1, (hvar v hv).2]; exact ht.2.2.2.2.2.2.2.1 v hv
  · rw [htrl i hi, htrl j (Nat.lt_trans hji hi)]
    have hli := (ht.2.2.2.2.2.1 i hi).1; have hlj := (ht.2.2.2.2.2.1 j (Nat.lt_trans hji hi)).1
    rw [(hvar _ (n_div2_lt hli)).1, (hvar _ (n_div2_lt hlj)).1, (hvar _ (n_div2_lt hli)).2]
    exact ht.2.2.2.2.2.2.2.2.1 i j hji hi
  · rw [htrl i hi]; have hli := (ht.2.2.2.2.2.1 i hi).1
    rw [(hvar _ (n_div2_lt hli)).1, (hvar _ (n_div2_lt hli)).2]
    rcases ht.2.2.2.2.2.2.2.2.2.1 i hi with hdec | ⟨hrlt, hmem, hoth⟩
    · exact Or.inl hdec
    · right; have ⟨hsz, hfwd, hrev⟩ := hcl _ hrlt
      refine ⟨Nat.lt_of_lt_of_le hrlt hnc, hrev _ hmem, fun k0 hk0 hne' => ?_⟩
      rw [hsz] at hk0; rcases hfwd k0 hk0 with ⟨k1, hk1, hlk⟩; rw [hlk] at hne' ⊢
      rcases hoth k1 hk1 hne' with ⟨j, hji, hj⟩
      exact ⟨j, hji, by rw [htrl j (Nat.lt_trans hji hi)]; exact hj⟩
  · have ⟨hielt, hiall⟩ := ht.2.2.2.2.2.2.2.2.2.2 hne; have ⟨hsz, hfwd, _⟩ := hcl _ hielt
    refine ⟨Nat.lt_of_lt_of_le hielt hnc, fun k0 hk0 => ?_⟩
    rw [hsz] at hk0; rcases hfwd k0 hk0 with ⟨k1, hk1, hlk⟩; rw [hlk]
    rcases hiall k1 hk1 with ⟨i, hi, hti, hl0⟩; have hli := (ht.2.2.2.2.2.1 i hi).1
    have hdv : dk6Lit scr (scr[fkhIncons]?.getD 0xFFFFFFFF#32).toNat k1 / 2 =
        (scr[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat + i]?.getD 0#32).toNat / 2 := by
      rw [hti, fa1_nat_xor1_div2]
    refine ⟨i, hi, by rw [htrl i hi]; exact hti, ?_⟩
    rw [(hvar _ (hdv ▸ n_div2_lt hli)).1]; exact hl0

public theorem dk6_flagsClean_congr {scr scr' : List (BitVec 32)}
    (hmv : scr'[fkhMaxV]? = scr[fkhMaxV]?)
    (hnv : scr'[fkhNv]? = scr[fkhNv]?)
    (hfl : ∀ v < (scr[fkhNv]?.getD 0#32).toNat,
      (scr'[4224 + 6 * (scr[fkhMaxV]?.getD 0#32).toNat + v]?.getD 0#32 &&& 2#32) =
        (scr[4224 + 6 * (scr[fkhMaxV]?.getD 0#32).toNat + v]?.getD 0#32 &&& 2#32))
    (hc : DefK6FlagsClean scr) : DefK6FlagsClean scr' := by
  dsimp only [DefK6FlagsClean] at hc ⊢
  rw [hmv, hnv]
  intro v hv; rw [hfl v hv]; exact hc v hv

public theorem dk6_origPres_refl (scr : List (BitVec 32)) : DefK6OrigPres scr scr :=
  ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl, fun k hk => ⟨k, hk, rfl⟩⟩⟩

public theorem dk6_origPres_trans {s1 s2 s3 : List (BitVec 32)}
    (h12 : DefK6OrigPres s1 s2) (h23 : DefK6OrigPres s2 s3) : DefK6OrigPres s1 s3 := by
  refine ⟨h23.1.trans h12.1, h23.2.1.trans h12.2.1, fun cid hcid => ?_⟩
  have hcid2 : cid < (s2[fkhOrigNc]?.getD 0#32).toNat := by rw [h12.1]; exact hcid
  have ⟨ha1, hs1, hl1⟩ := h12.2.2 cid hcid
  have ⟨ha2, hs2, hl2⟩ := h23.2.2 cid hcid2
  refine ⟨ha2.trans ha1, hs2.trans hs1, fun k hk => ?_⟩
  rcases hl1 k hk with ⟨k1, hk1, heq1⟩
  rcases hl2 k1 hk1 with ⟨k2, hk2, heq2⟩
  exact ⟨k2, hk2, heq2.trans heq1⟩

public theorem dk6_inv_of_set_ticks {scr : List (BitVec 32)} {tk : BitVec 32}
    (hok : FidK6BufOk scr) (hinv : DefK6Inv scr) :
    DefK6Inv (scr.set fkhTicks tk) ∧ DefK6OrigPres scr (scr.set fkhTicks tk) := by
  have hne : ∀ idx, idx ≠ fkhTicks → (scr.set fkhTicks tk)[idx]? = scr[idx]? :=
    fun _ h => List.getElem?_set_ne h.symm
  have hge : ∀ idx, 4224 ≤ idx → (scr.set fkhTicks tk)[idx]? = scr[idx]? :=
    fun _ h => hne _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : fkhTicks < 4224) h))
  have hcl_eq : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
      (scr.set fkhTicks tk)[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scr[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? ∧
      (scr.set fkhTicks tk)[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scr[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? ∧
      (scr.set fkhTicks tk)[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? =
        scr[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + cid]? :=
    fun _ _ => ⟨hge _ k_ge4224, hge _ k_ge4224, hge _ k_ge4224⟩
  have har_eq : ∀ k, (scr.set fkhTicks tk)[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + k]? =
      scr[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + k]? := fun _ => hge _ k_ge4224
  have hsz_eq : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
      dk6Sz (scr.set fkhTicks tk) cid = dk6Sz scr cid := fun cid h => by
    dsimp only [dk6Sz, dk6Meta]; rw [hne fkhMaxV (by decide), (hcl_eq cid h).2.1]
  have hlit_eq : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, ∀ k,
      dk6Lit (scr.set fkhTicks tk) cid k = dk6Lit scr cid k := fun cid h k => by
    dsimp only [dk6Lit, dk6Off]; rw [hne fkhMaxV (by decide), (hcl_eq cid h).1]
    exact congrArg (fun o => (o.getD 0#32).toNat)
      (hge _ (Nat.le_trans k_ge4224 (Nat.le_add_right _ _)))
  have hbuf' : FidK6BufOk (scr.set fkhTicks tk) :=
    fidK6BufOk_of_pres hok List.length_set (hne fkhMaxV (by decide)) (hne fkhNc (by decide))
      (hne fkhAlen (by decide)) (hne fkhAcap (by decide))
      (fun cid h => ⟨(hcl_eq cid h).1, by rw [(hcl_eq cid h).2.1], by rw [(hcl_eq cid h).2.1],
        (hcl_eq cid h).2.2⟩)
  refine ⟨⟨hbuf',
    dk6_clauses_congr (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
      (hne _ (by decide)) (hne _ (by decide)) hcl_eq (fun k _ => har_eq k) hinv.2.1,
    dk6_units_congr (hne _ (by decide))
      (by rw [hne fkhNc (by decide)]; exact Nat.le_refl _) (hne _ (by decide))
      (fun _ _ => hge _ k_ge4224) (fun cid h => by rw [(hcl_eq cid h).2.1]) hinv.2.2.1,
    let ⟨chs, hch⟩ := hinv.2.2.2.1
    ⟨chs, dk6_watches_congr (hne _ (by decide)) (hne _ (by decide))
      (by rw [hne fkhNc (by decide)]; exact Nat.le_refl _)
      (fun _ _ => ⟨hge _ k_ge4224, hge _ k_ge4224⟩)
      (fun _ _ => ⟨hge _ k_ge4224, hge _ k_ge4224⟩)
      (fun cid h => ⟨hsz_eq cid h, fun _ => ⟨hlit_eq cid h 0, hlit_eq cid h 1⟩⟩) hch⟩,
    dk6_trail_congr (hne _ (by decide)) (hne _ (by decide))
      (by rw [hne fkhNc (by decide)]; exact Nat.le_refl _)
      (hne _ (by decide)) (hne _ (by decide)) (hne _ (by decide))
      (fun _ _ => ⟨hge _ (Nat.le_add_right _ _), hge _ k_ge4224⟩)
      (fun _ _ => hge _ k_ge4224) (fun _ _ => hge _ k_ge4224)
      (fun cid h => ⟨hsz_eq cid h, fun j hj => ⟨j, hj, hlit_eq cid h j⟩, fun l ⟨m, hm, hlm⟩ =>
        ⟨m, by rw [hsz_eq cid h]; exact hm, by rw [hlit_eq cid h m]; exact hlm⟩⟩)
      hinv.2.2.2.2.1,
    dk6_flagsClean_congr (hne _ (by decide)) (hne _ (by decide))
      (fun _ _ => by rw [hge _ k_ge4224]) hinv.2.2.2.2.2⟩,
    ⟨hne fkhOrigNc (by decide), hne fkhMaxV (by decide), fun cid hcid => by
      have hcid_nc : cid < (scr[fkhNc]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hcid hinv.2.1.2.1
      refine ⟨by dsimp only [dk6Aux]; rw [hne fkhMaxV (by decide), (hcl_eq cid hcid_nc).2.2],
        hsz_eq cid hcid_nc, fun k hk => ⟨k, by rw [hsz_eq cid hcid_nc]; exact hk,
          hlit_eq cid hcid_nc k⟩⟩⟩⟩

public theorem dk6_wchain_append {scr scr' : List (BitVec 32)} {mv : Nat}
    {head : BitVec 32} {ws : List Nat} {w : Nat}
    (hw_lt : w < 8 * mv) (hnd : ws.Nodup) (hnot : w ∉ ws)
    (hwn_w : scr'[4224 + 13 * mv + w]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hlast : ∀ t, ws.getLast? = some t →
      scr'[4224 + 13 * mv + t]?.getD 0xFFFFFFFF#32 = BitVec.ofNat 32 w)
    (hmid : ∀ u ∈ ws, ws.getLast? ≠ some u →
      scr'[4224 + 13 * mv + u]? = scr[4224 + 13 * mv + u]?)
    (hc : DefK6WChain scr mv head ws) (hne : ws ≠ []) :
    DefK6WChain scr' mv head (ws ++ [w]) := by
  induction hc with
  | nil => exact absurd rfl hne
  | @cons u us hu hrest ih =>
    cases us with
    | nil =>
      simp only [List.cons_append, List.nil_append]
      refine .cons hu ?_
      rw [hlast u (by simp)]
      exact .cons hw_lt (by rw [hwn_w]; exact .nil)
    | cons u2 us2 =>
      simp only [List.cons_append]
      have hnd' := List.nodup_cons.mp hnd
      have hgl : (u :: u2 :: us2).getLast? = (u2 :: us2).getLast? := by simp
      have hne_last : (u :: u2 :: us2).getLast? ≠ some u := fun h => by
        rw [hgl] at h; exact hnd'.1 (List.mem_of_getLast? h)
      refine .cons hu ?_
      rw [hmid u (List.mem_cons_self ..) hne_last]
      exact ih hnd'.2 (fun h => hnot (List.mem_cons_of_mem _ h))
        (fun t ht => hlast t (hgl.trans ht))
        (fun x hx hxne => hmid x (List.mem_cons_of_mem _ hx) (by rwa [hgl]))
        (by simp)

public theorem dk6_chains_flatten_nodup_append {chains : List (List Nat)} {l w : Nat}
    (hl : l < chains.length) (hnd : chains.flatten.Nodup) (hnot : w ∉ chains.flatten) :
    (chains.set l (chains[l]?.getD [] ++ [w])).flatten.Nodup := by
  have hmem_l : ∀ x ∈ chains[l]?.getD [], x ∈ chains.flatten := fun x hx => by
    rw [List.getElem?_eq_getElem hl, Option.getD_some] at hx
    exact List.mem_flatten.mpr ⟨chains[l]'hl, List.getElem_mem hl, hx⟩
  have hflat : ∀ (xs : List (List Nat)) (i : Nat), i < xs.length →
      xs.flatten.Nodup → w ∉ xs.flatten →
      (xs.set i (xs[i]?.getD [] ++ [w])).flatten.Nodup := by
    intro xs
    induction xs with
    | nil => intro i hi; simp at hi
    | cons hd tl ih =>
      intro i hi hnd_x hnot_x
      cases i with
      | zero =>
        simp only [List.set_cons_zero, List.getElem?_cons_zero, Option.getD_some,
          List.flatten_cons, List.append_assoc, List.singleton_append]
        rw [List.flatten_cons, List.nodup_append] at hnd_x
        rw [List.flatten_cons, List.mem_append, not_or] at hnot_x
        rw [List.nodup_append]
        refine ⟨hnd_x.1, List.nodup_cons.mpr ⟨hnot_x.2, hnd_x.2.1⟩, fun a ha b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact fun heq => hnot_x.1 (heq ▸ ha)
        · exact hnd_x.2.2 a ha b hb'
      | succ i' =>
        simp only [List.set_cons_succ, List.getElem?_cons_succ, List.flatten_cons]
        rw [List.flatten_cons, List.nodup_append] at hnd_x
        rw [List.flatten_cons, List.mem_append, not_or] at hnot_x
        rw [List.nodup_append]
        refine ⟨hnd_x.1, ih i' (by simpa using hi) hnd_x.2.1 hnot_x.2, fun a ha b hb => ?_⟩
        rcases List.mem_flatten.mp hb with ⟨c, hc, hbc⟩
        rcases List.mem_iff_getElem.mp hc with ⟨j, hj, rfl⟩
        rw [List.length_set] at hj
        by_cases hji : j = i'
        · subst hji
          rw [List.getElem_set_self] at hbc
          rcases List.mem_append.mp hbc with hb1 | hb2
          · rw [List.getElem?_eq_getElem (l := tl) (by simpa [List.length_set] using hj),
              Option.getD_some] at hb1
            exact hnd_x.2.2 a ha b (List.mem_flatten.mpr
              ⟨tl[j]'(by simpa [List.length_set] using hj),
               List.getElem_mem (by simpa [List.length_set] using hj), hb1⟩)
          · simp only [List.mem_singleton] at hb2; subst hb2
            exact fun heq => hnot_x.1 (heq ▸ ha)
        · rw [List.getElem_set_ne (Ne.symm hji)] at hbc
          exact hnd_x.2.2 a ha b (List.mem_flatten.mpr ⟨tl[j]'hj, List.getElem_mem hj, hbc⟩)
  exact hflat chains l hl hnd hnot

public theorem dk6_chains_nodup_at :
    ∀ {chains : List (List Nat)} {l : Nat},
      l < chains.length → chains.flatten.Nodup → (chains[l]?.getD []).Nodup
  | [], _, hl, _ => absurd hl (by simp)
  | hd :: tl, 0, _, hnd => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    simpa using hnd.1
  | hd :: tl, l + 1, hl, hnd => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    simpa using dk6_chains_nodup_at (chains := tl) (l := l) (by simpa using hl) hnd.2.1

public theorem dk6_chains_disjoint_at :
    ∀ {chains : List (List Nat)} {l1 l2 : Nat},
      l1 < chains.length → l2 < chains.length → l1 ≠ l2 →
      chains.flatten.Nodup → ∀ {x : Nat},
      x ∈ chains[l1]?.getD [] → x ∈ chains[l2]?.getD [] → False
  | [], _, _, hl1, _, _, _, _, _, _ => absurd hl1 (by simp)
  | hd :: tl, 0, 0, _, _, hne, _, _, _, _ => absurd rfl hne
  | hd :: tl, 0, l2 + 1, _, hl2, _, hnd, x, hx1, hx2 => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    simp only [List.getElem?_cons_zero, Option.getD_some] at hx1
    have hl2' : l2 < tl.length := by simpa using hl2
    simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem hl2', Option.getD_some] at hx2
    exact hnd.2.2 x hx1 x (List.mem_flatten.mpr ⟨tl[l2]'hl2', List.getElem_mem hl2', hx2⟩) rfl
  | hd :: tl, l1 + 1, 0, hl1, _, _, hnd, x, hx1, hx2 => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    simp only [List.getElem?_cons_zero, Option.getD_some] at hx2
    have hl1' : l1 < tl.length := by simpa using hl1
    simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem hl1', Option.getD_some] at hx1
    exact hnd.2.2 x hx2 x (List.mem_flatten.mpr ⟨tl[l1]'hl1', List.getElem_mem hl1', hx1⟩) rfl
  | hd :: tl, l1 + 1, l2 + 1, hl1, hl2, hne, hnd, x, hx1, hx2 => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    exact dk6_chains_disjoint_at (chains := tl) (l1 := l1) (l2 := l2)
      (by simpa using hl1) (by simpa using hl2) (fun h => hne (congrArg Nat.succ h))
      hnd.2.1 (by simpa using hx1) (by simpa using hx2)

public theorem dk6_watch_step_ok {scr scr' : List (BitVec 32)} {chains : List (List Nat)}
    {l w : Nat} {val : BitVec 32}
    (hok : FidK6BufOk scr) (hw : DefK6WatchesOkWith scr chains)
    (hnv_le : (scr[fkhNv]?.getD 0#32).toNat ≤ (scr[fkhMaxV]?.getD 0#32).toNat)
    (hl : l < 2 * (scr[fkhNv]?.getD 0#32).toNat)
    (hw_lt : w < 2 * (scr[fkhNc]?.getD 0#32).toNat)
    (hw_fresh : w ∉ chains.flatten)
    (hsz2 : 2 ≤ dk6Sz scr (w / 2))
    (hl_in : l = dk6Lit scr (w / 2) 0 ∨ l = dk6Lit scr (w / 2) 1)
    (hval : (val &&& 0x80000000#32) ≠ 0#32 →
      dk6Sz scr (w / 2) = 2 ∧
      ((l = dk6Lit scr (w / 2) 0 ∧ (val &&& 0x7FFFFFFF#32).toNat = dk6Lit scr (w / 2) 1) ∨
       (l = dk6Lit scr (w / 2) 1 ∧ (val &&& 0x7FFFFFFF#32).toNat = dk6Lit scr (w / 2) 0)))
    (hpair : ∀ l' < 2 * (scr[fkhNv]?.getD 0#32).toNat, ∀ u ∈ chains[l']?.getD [],
      u / 2 = w / 2 →
      (l = dk6Lit scr (w / 2) 0 ∧ l' = dk6Lit scr (w / 2) 1) ∨
      (l = dk6Lit scr (w / 2) 1 ∧ l' = dk6Lit scr (w / 2) 0))
    (hlen : scr'.length = scr.length)
    (hpres : ∀ idx < scr.length,
      (idx < 4224 + 11 * (scr[fkhMaxV]?.getD 0#32).toNat ∨
        (4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat ≤ idx ∧
          idx < 4224 + 45 * (scr[fkhMaxV]?.getD 0#32).toNat) ∨
        4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat ≤ idx) →
      scr'[idx]? = scr[idx]?)
    (hwblit : scr'[4224 + 21 * (scr[fkhMaxV]?.getD 0#32).toNat + w]?.getD 0#32 = val)
    (hwblit_o : ∀ u < 8 * (scr[fkhMaxV]?.getD 0#32).toNat, u ≠ w →
      scr'[4224 + 21 * (scr[fkhMaxV]?.getD 0#32).toNat + u]? =
        scr[4224 + 21 * (scr[fkhMaxV]?.getD 0#32).toNat + u]?)
    (hwnext_w : scr'[4224 + 13 * (scr[fkhMaxV]?.getD 0#32).toNat + w]?.getD 0xFFFFFFFF#32 =
      0xFFFFFFFF#32)
    (hwtail_l : scr'[4224 + 45 * (scr[fkhMaxV]?.getD 0#32).toNat + l]?.getD 0xFFFFFFFF#32 =
      BitVec.ofNat 32 w)
    (hwtail_o : ∀ l' < 2 * (scr[fkhNv]?.getD 0#32).toNat, l' ≠ l →
      scr'[4224 + 45 * (scr[fkhMaxV]?.getD 0#32).toNat + l']? =
        scr[4224 + 45 * (scr[fkhMaxV]?.getD 0#32).toNat + l']?)
    (hlink :
      ((chains[l]?.getD [] = [] ∧
        scr'[4224 + 11 * (scr[fkhMaxV]?.getD 0#32).toNat + l]?.getD 0xFFFFFFFF#32 =
          BitVec.ofNat 32 w ∧
        (∀ l' < 2 * (scr[fkhNv]?.getD 0#32).toNat, l' ≠ l →
          scr'[4224 + 11 * (scr[fkhMaxV]?.getD 0#32).toNat + l']? =
            scr[4224 + 11 * (scr[fkhMaxV]?.getD 0#32).toNat + l']?) ∧
        (∀ u < 8 * (scr[fkhMaxV]?.getD 0#32).toNat, u ≠ w →
          scr'[4224 + 13 * (scr[fkhMaxV]?.getD 0#32).toNat + u]? =
            scr[4224 + 13 * (scr[fkhMaxV]?.getD 0#32).toNat + u]?)) ∨
       (∃ t, (chains[l]?.getD []).getLast? = some t ∧ t < 8 * (scr[fkhMaxV]?.getD 0#32).toNat ∧
        (∀ l' < 2 * (scr[fkhNv]?.getD 0#32).toNat,
          scr'[4224 + 11 * (scr[fkhMaxV]?.getD 0#32).toNat + l']? =
            scr[4224 + 11 * (scr[fkhMaxV]?.getD 0#32).toNat + l']?) ∧
        scr'[4224 + 13 * (scr[fkhMaxV]?.getD 0#32).toNat + t]?.getD 0xFFFFFFFF#32 =
          BitVec.ofNat 32 w ∧
        (∀ u < 8 * (scr[fkhMaxV]?.getD 0#32).toNat, u ≠ w → u ≠ t →
          scr'[4224 + 13 * (scr[fkhMaxV]?.getD 0#32).toNat + u]? =
            scr[4224 + 13 * (scr[fkhMaxV]?.getD 0#32).toNat + u]?)))) :
    DefK6WatchesOkWith scr' (chains.set l (chains[l]?.getD [] ++ [w])) := by
  have _ := hnv_le; have _ := hlen
  have hfit := fidK6BufOk_fit hok; have hnc_le := hok.2.2.2.2.1
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  have h2nc_le : 2 * (scr[fkhNc]?.getD 0#32).toNat ≤ 8 * mv :=
    Nat.mul_assoc 2 4 mv ▸ n_mul2_le hnc_le
  have hhdr : ∀ idx, decide (idx < 4224) = true → scr'[idx]? = scr[idx]? := fun idx hi =>
    hpres idx (k_hdr_lt hfit hi)
      (Or.inl (Nat.lt_of_lt_of_le (of_decide_eq_true hi) (Nat.le_add_right _ _)))
  have hmv' := hhdr fkhMaxV rfl; have hnv' := hhdr fkhNv rfl; have hnc' := hhdr fkhNc rfl
  have hmv_n : (scr'[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hmv']
  have hnv_n : (scr'[fkhNv]?.getD 0#32).toNat = (scr[fkhNv]?.getD 0#32).toNat := by rw [hnv']
  have hnc_n : (scr'[fkhNc]?.getD 0#32).toNat = (scr[fkhNc]?.getD 0#32).toNat := by rw [hnc']
  have hcl_sz : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, dk6Sz scr' cid = dk6Sz scr cid :=
    fun cid hcid => by
      have hcid4 := Nat.lt_of_lt_of_le hcid hnc_le
      dsimp only [dk6Sz, dk6Meta]
      rw [hmv_n, hpres (4224 + 33 * mv + cid) (k_reg_lt_len 33 4 hcid4 hfit rfl)
        (Or.inr (Or.inl ⟨k_reg_ge_base 29 33 rfl, k_reg_lt_base 33 4 45 hcid4 rfl⟩))]
  have hcl_lit : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scr cid,
      dk6Lit scr' cid k = dk6Lit scr cid k := fun cid hcid k hk => by
    have hcid4 := Nat.lt_of_lt_of_le hcid hnc_le; have hcb := (hok.2.2.2.2.2.2 cid hcid).1
    dsimp only [dk6Lit, dk6Off]
    rw [hmv_n, hpres (4224 + 29 * mv + cid) (k_reg_lt_len 29 4 hcid4 hfit rfl)
      (Or.inr (Or.inl ⟨k_reg_ge_base 29 29 rfl, k_reg_lt_base 29 4 45 hcid4 rfl⟩))]
    have hlt_ar :
        4224 + 47 * mv + (scr[4224 + 29 * mv + cid]?.getD 0#32).toNat + k < scr.length :=
      Nat.add_assoc _ _ _ ▸ k_ar_lt_len (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hcb) hfit
    rw [hpres _ hlt_ar (Or.inr (Or.inr
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))]
  have hl_ch : l < chains.length := by rw [hw.1]; exact hl
  have hnot_ch : ∀ li < 2 * (scr[fkhNv]?.getD 0#32).toNat, ∀ u ∈ chains[li]?.getD [], u ≠ w :=
    fun li hli u hu h => by
      have hli_ch : li < chains.length := by rw [hw.1]; exact hli
      rw [List.getElem?_eq_getElem hli_ch, Option.getD_some] at hu
      exact hw_fresh (List.mem_flatten.mpr ⟨chains[li]'hli_ch, List.getElem_mem hli_ch, h ▸ hu⟩)
  have hnot_l : w ∉ chains[l]?.getD [] := fun hm => hnot_ch l hl w hm rfl
  dsimp only [DefK6WatchesOkWith]; rw [hmv_n, hnv_n, hnc_n]
  refine ⟨by rw [List.length_set, hw.1], dk6_chains_flatten_nodup_append hl_ch hw.2.1 hw_fresh,
    fun l' hl' => ?_, fun l' hl' u hu => ?_, fun l1 hl1 l2 hl2 u1 hu1 u2 hu2 hne hdiv => ?_⟩
  · by_cases hll : l' = l
    · subst hll
      rw [List.getElem?_set_self hl_ch, Option.getD_some, hwtail_l, List.getLast?_append]
      · simp only [List.getLast?_singleton]; refine ⟨?_, rfl⟩
        rcases hlink with ⟨hemp, hwh_l, _, _⟩ | ⟨t, ht_last, _, hwh_all, hwn_t, hwn_o⟩
        · rw [hemp, List.nil_append, hwh_l]
          exact .cons (Nat.lt_of_lt_of_le hw_lt h2nc_le) (by rw [hwnext_w]; exact .nil)
        · have hne : chains[l']?.getD [] ≠ [] := by intro h; rw [h] at ht_last; simp at ht_last
          rw [hwh_all l' hl']
          refine dk6_wchain_append (Nat.lt_of_lt_of_le hw_lt h2nc_le)
            (dk6_chains_nodup_at hl_ch hw.2.1) hnot_l hwnext_w
            (fun t' ht' => by rw [Option.some.inj (ht'.symm.trans ht_last)]; exact hwn_t)
            (fun u hu hne_u => hwn_o u (Nat.lt_of_lt_of_le (hw.2.2.2.1 l' hl' u hu).1 h2nc_le)
              (hnot_ch l' hl' u hu) (fun h => hne_u (by rw [ht_last, h])))
            (hw.2.2.1 l' hl').1 hne
    · rw [List.getElem?_set_ne (Ne.symm hll), hwtail_o l' hl' hll]
      refine ⟨?_, (hw.2.2.1 l' hl').2⟩
      have hl'_ch : l' < chains.length := by rw [hw.1]; exact hl'
      rcases hlink with ⟨_, _, hwh_o, hwn_o⟩ | ⟨t, ht_last, _, hwh_all, _, hwn_o⟩
      · rw [hwh_o l' hl' hll]
        exact dk6_wchain_congr (fun u hu => hwn_o u
          (Nat.lt_of_lt_of_le (hw.2.2.2.1 l' hl' u hu).1 h2nc_le) (hnot_ch l' hl' u hu))
          (hw.2.2.1 l' hl').1
      · rw [hwh_all l' hl']
        exact dk6_wchain_congr (fun u hu => hwn_o u
          (Nat.lt_of_lt_of_le (hw.2.2.2.1 l' hl' u hu).1 h2nc_le) (hnot_ch l' hl' u hu)
          (fun h => dk6_chains_disjoint_at hl'_ch hl_ch hll hw.2.1 hu
            (h ▸ List.mem_of_getLast? ht_last))) (hw.2.2.1 l' hl').1
  · by_cases hll : l' = l
    · subst hll; rw [List.getElem?_set_self hl_ch, Option.getD_some] at hu
      rcases List.mem_append.mp hu with hu1 | hu2
      · have hwo := hw.2.2.2.1 l' hl' u hu1; have hcid := n_div2_lt hwo.1
        rw [hcl_sz _ hcid, hcl_lit _ hcid 0 (Nat.lt_of_lt_of_le (by decide) hwo.2.1),
          hcl_lit _ hcid 1 (Nat.lt_of_lt_of_le (by decide) hwo.2.1),
          hwblit_o u (Nat.lt_of_lt_of_le hwo.1 h2nc_le) (hnot_ch l' hl' u hu1)]; exact hwo
      · simp only [List.mem_singleton] at hu2; subst hu2; have hcid := n_div2_lt hw_lt
        rw [hcl_sz _ hcid, hcl_lit _ hcid 0 (Nat.lt_of_lt_of_le (by decide) hsz2),
          hcl_lit _ hcid 1 (Nat.lt_of_lt_of_le (by decide) hsz2), hwblit]
        exact ⟨hw_lt, hsz2, hl_in, hval⟩
    · rw [List.getElem?_set_ne (Ne.symm hll)] at hu
      have hwo := hw.2.2.2.1 l' hl' u hu; have hcid := n_div2_lt hwo.1
      rw [hcl_sz _ hcid, hcl_lit _ hcid 0 (Nat.lt_of_lt_of_le (by decide) hwo.2.1),
        hcl_lit _ hcid 1 (Nat.lt_of_lt_of_le (by decide) hwo.2.1),
        hwblit_o u (Nat.lt_of_lt_of_le hwo.1 h2nc_le) (hnot_ch l' hl' u hu)]; exact hwo
  · have hmem_split : ∀ {li u}, li < 2 * (scr[fkhNv]?.getD 0#32).toNat →
        u ∈ (chains.set l (chains[l]?.getD [] ++ [w]))[li]?.getD [] →
        u ∈ chains[li]?.getD [] ∨ (li = l ∧ u = w) := fun {li u} _ hm => by
      by_cases hli : li = l
      · subst hli; rw [List.getElem?_set_self hl_ch, Option.getD_some] at hm
        rcases List.mem_append.mp hm with h1 | h2
        · exact Or.inl h1
        · simp only [List.mem_singleton] at h2; exact Or.inr ⟨rfl, h2⟩
      · rw [List.getElem?_set_ne (Ne.symm hli)] at hm; exact Or.inl hm
    rcases hmem_split hl1 hu1 with hm1 | ⟨rfl, rfl⟩
    · rcases hmem_split hl2 hu2 with hm2 | ⟨rfl, rfl⟩
      · have hu1_o := hw.2.2.2.1 l1 hl1 u1 hm1; have hcid := n_div2_lt hu1_o.1
        rw [hcl_lit _ hcid 0 (Nat.lt_of_lt_of_le (by decide) hu1_o.2.1),
          hcl_lit _ hcid 1 (Nat.lt_of_lt_of_le (by decide) hu1_o.2.1)]
        exact hw.2.2.2.2 l1 hl1 l2 hl2 u1 hm1 u2 hm2 hne hdiv
      · have hcid := n_div2_lt hw_lt
        rw [hdiv, hcl_lit _ hcid 0 (Nat.lt_of_lt_of_le (by decide) hsz2),
          hcl_lit _ hcid 1 (Nat.lt_of_lt_of_le (by decide) hsz2)]
        rcases hpair l1 hl1 u1 hm1 hdiv with ⟨h0, h1⟩ | ⟨h1, h0⟩
        · exact Or.inr ⟨h1, h0⟩
        · exact Or.inl ⟨h0, h1⟩
    · rcases hmem_split hl2 hu2 with hm2 | ⟨_, rfl⟩
      · have hcid := n_div2_lt hw_lt
        rw [hcl_lit _ hcid 0 (Nat.lt_of_lt_of_le (by decide) hsz2),
          hcl_lit _ hcid 1 (Nat.lt_of_lt_of_le (by decide) hsz2)]
        exact hpair l2 hl2 u2 hm2 hdiv.symm
      · exact absurd rfl hne

/-- Pure backtrack-finish lemma: if `scr'` agrees with `scr` outside the popped suffix
`[te' .. te0)` and sets `FKH_TRL_END = te'`, `FKH_LVL = target_lvl`, clearing `vals`/`lvl`/`rsn`
on every popped variable `trl[i]/2` (`te' ≤ i < te0`, all with `lvl > target_lvl`) and stopping
when `te' = 0` or `lvl[trl[te'-1]/2] ≤ target_lvl`, then `DefK6BtPost scr target_lvl scr'`. -/
public theorem dk6_bt_finish_ok {scr scr' : List (BitVec 32)} {target_lvl : BitVec 32}
    {te' : Nat}
    (hok : FidK6BufOk scr) (hcl : DefK6ClausesOk scr) (htr : DefK6TrailOk scr)
    (htgt : target_lvl = 0#32 ∨
      ∃ i < (scr[fkhTrlEnd]?.getD 0#32).toNat,
        scr[4224 + (scr[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat +
            i]?.getD 0#32).toNat / 2]?.getD 0#32 =
          target_lvl)
    (hte'_le : te' ≤ (scr[fkhTrlEnd]?.getD 0#32).toNat)
    (hpop_gt : ∀ i, te' ≤ i → i < (scr[fkhTrlEnd]?.getD 0#32).toNat →
      target_lvl.toNat <
        (scr[4224 + (scr[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat +
            i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat)
    (hstop : 0 < te' →
      (scr[4224 + (scr[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat +
          (te' - 1)]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
        target_lvl.toNat)
    (hlen : scr'.length = scr.length)
    (hpres : ∀ idx < scr.length,
      (idx < 4195 ∨ (4199 ≤ idx ∧ idx < 4202) ∨ (4203 ≤ idx ∧ idx < 4224) ∨
        (4224 + 2 * (scr[fkhMaxV]?.getD 0#32).toNat ≤ idx ∧
          idx < 4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat) ∨
        4224 + 11 * (scr[fkhMaxV]?.getD 0#32).toNat ≤ idx) →
      scr'[idx]? = scr[idx]?)
    (hlvl' : scr'[fkhLvl]?.getD 0#32 = target_lvl)
    (hte_eq : (scr'[fkhTrlEnd]?.getD 0#32).toNat = te')
    (hcleared : ∀ i, te' ≤ i → i < (scr[fkhTrlEnd]?.getD 0#32).toNat →
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      let l := (scr[4224 + 5 * mv + i]?.getD 0#32).toNat
      scr'[4224 + l / 2]?.getD 0#32 = 0#32 ∧
      scr'[4224 + mv + l / 2]?.getD 0#32 = 0xFFFFFFFF#32 ∧
      scr'[4224 + 9 * mv + l]?.getD 0#32 = 0#32 ∧
      scr'[4224 + 9 * mv + (l ^^^ 1)]?.getD 0#32 = 0#32)
    (hkept : ∀ v < (scr[fkhNv]?.getD 0#32).toNat,
      (∀ i, te' ≤ i → i < (scr[fkhTrlEnd]?.getD 0#32).toNat →
        (scr[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat + i]?.getD 0#32).toNat / 2 ≠ v) →
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      scr'[4224 + v]? = scr[4224 + v]? ∧
      scr'[4224 + mv + v]? = scr[4224 + mv + v]? ∧
      scr'[4224 + 9 * mv + 2 * v]? = scr[4224 + 9 * mv + 2 * v]? ∧
      scr'[4224 + 9 * mv + (2 * v + 1)]? = scr[4224 + 9 * mv + (2 * v + 1)]?) :
    DefK6TrailOk scr' ∧
    scr'[fkhLvl]?.getD 0#32 = target_lvl ∧
    (scr'[fkhTrlEnd]?.getD 0#32).toNat ≤ (scr[fkhTrlEnd]?.getD 0#32).toNat ∧
    (∀ i < (scr'[fkhTrlEnd]?.getD 0#32).toNat,
      scr'[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat + i]? =
        scr[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat + i]?) ∧
    (∀ i < (scr[fkhTrlEnd]?.getD 0#32).toNat,
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      let l := (scr[4224 + 5 * mv + i]?.getD 0#32).toNat
      (scr[4224 + l / 2]?.getD 0#32).toNat ≤ target_lvl.toNat ↔
        i < (scr'[fkhTrlEnd]?.getD 0#32).toNat) ∧
    (∀ v < (scr[fkhNv]?.getD 0#32).toNat,
      (scr[4224 + v]?.getD 0#32).toNat > target_lvl.toNat →
        scr'[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + 2 * v]?.getD 0#32 = 0#32 ∧
        scr'[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + 2 * v + 1]?.getD 0#32 = 0#32) := by
  have _ := hlen; have hfit := fidK6BufOk_fit hok; have hnc_le := hok.2.2.2.2.1
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nv := (scr[fkhNv]?.getD 0#32).toNat
  let te := (scr[fkhTrlEnd]?.getD 0#32).toNat
  have hmv' : scr'[fkhMaxV]? = scr[fkhMaxV]? :=
    hpres fkhMaxV (k_hdr_lt hfit rfl) (Or.inr (Or.inr (Or.inl (by decide))))
  have hnv' : scr'[fkhNv]? = scr[fkhNv]? := hpres fkhNv (k_hdr_lt hfit rfl) (Or.inl (by decide))
  have hnc' : scr'[fkhNc]? = scr[fkhNc]? := hpres fkhNc (k_hdr_lt hfit rfl) (Or.inl (by decide))
  have hinc' : scr'[fkhIncons]? = scr[fkhIncons]? :=
    hpres fkhIncons (k_hdr_lt hfit rfl) (Or.inr (Or.inl (by decide)))
  have hmv_n : (scr'[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hmv']
  have hnv_n : (scr'[fkhNv]?.getD 0#32).toNat = nv := by rw [hnv']
  have hnc_n : (scr'[fkhNc]?.getD 0#32).toNat = (scr[fkhNc]?.getD 0#32).toNat := by rw [hnc']
  have htrl_eq : ∀ i < te, scr'[4224 + 5 * mv + i]? = scr[4224 + 5 * mv + i]? := fun i hi => by
    have himv : i < 1 * mv := k_mul1 (Nat.lt_of_lt_of_le hi (Nat.le_trans htr.1 hcl.1))
    exact hpres _ (k_reg_lt_len 5 1 himv hfit rfl)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨k_reg_ge_base 2 5 rfl, k_reg_lt_base 5 1 9 himv rfl⟩))))
  have hsz_eq : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, dk6Sz scr' cid = dk6Sz scr cid :=
    fun cid hcid => by
      dsimp only [dk6Sz, dk6Meta]
      rw [hmv_n, hpres _ (k_reg_lt_len 33 4 (Nat.lt_of_lt_of_le hcid hnc_le) hfit rfl)
        (Or.inr (Or.inr (Or.inr (Or.inr (k_reg_ge_base 11 33 rfl)))))]
  have hlit_eq : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scr cid,
      dk6Lit scr' cid k = dk6Lit scr cid k := fun cid hcid k hk => by
    have hcb := (hok.2.2.2.2.2.2 cid hcid).1
    have hoff_eq : scr'[4224 + 29 * mv + cid]? = scr[4224 + 29 * mv + cid]? :=
      hpres (4224 + 29 * mv + cid) (k_reg_lt_len 29 4 (Nat.lt_of_lt_of_le hcid hnc_le) hfit rfl)
        (Or.inr (Or.inr (Or.inr (Or.inr (k_reg_ge_base 11 29 rfl)))))
    dsimp only [dk6Lit, dk6Off]; rw [hmv_n, hoff_eq]
    have hlt_ar :
        4224 + 47 * mv + (scr[4224 + 29 * mv + cid]?.getD 0#32).toNat + k < scr.length :=
      Nat.add_assoc _ _ _ ▸ k_ar_lt_len (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hcb) hfit
    rw [hpres _ hlt_ar (Or.inr (Or.inr (Or.inr (Or.inr
      (Nat.le_trans (k_reg_ge_base 11 47 rfl) (Nat.le_add_right _ _))))))]
  have hle_iff : ∀ i < te,
      (scr[4224 + (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
        target_lvl.toNat ↔ i < te' := fun i hi =>
    ⟨fun hle => by
      by_cases hlt : i < te'
      · exact hlt
      · exact absurd hle (Nat.not_le_of_lt (hpop_gt i (Nat.le_of_not_lt hlt) hi)),
     fun hlt => by
      have hpos : 0 < te' := Nat.lt_of_le_of_lt (Nat.zero_le i) hlt
      by_cases heq : i = te' - 1
      · subst heq; exact hstop hpos
      · exact Nat.le_trans (htr.2.2.2.2.2.2.1 i (te' - 1)
          (Nat.lt_of_le_of_ne (Nat.le_pred_of_lt hlt) heq)
          (Nat.lt_of_lt_of_le (Nat.pred_lt (Nat.ne_of_gt hpos)) hte'_le)).2 (hstop hpos)⟩
  have hkept_l : ∀ v < nv, (∀ i, te' ≤ i → i < te →
      (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 ≠ v) →
      ∀ l, l / 2 = v → scr'[4224 + 9 * mv + l]? = scr[4224 + 9 * mv + l]? := fun v hv hnot l hl =>
    (n_eq_mul2_or hl).elim (fun h => h ▸ (hkept v hv hnot).2.2.1)
      (fun h => h ▸ (hkept v hv hnot).2.2.2)
  have hcleared_l : ∀ i, te' ≤ i → i < te → ∀ l,
      l / 2 = (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 →
      scr'[4224 + 9 * mv + l]?.getD 0#32 = 0#32 := fun i hi1 hi2 l hl =>
    (n_eq_or_xor1 hl).elim (fun h => h ▸ (hcleared i hi1 hi2).2.2.1)
      (fun h => h ▸ (hcleared i hi1 hi2).2.2.2)
  have hnot_pop_of_lt : ∀ i < te', ∀ j, te' ≤ j → j < te →
      (scr[4224 + 5 * mv + j]?.getD 0#32).toNat / 2 ≠
        (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 := fun i hi j hj1 hj2 heq =>
    (htr.2.2.2.2.2.2.1 i j (Nat.lt_of_lt_of_le hi hj1) hj2).1 heq.symm
  have htlvl_le : target_lvl.toNat ≤ te' := by
    rcases htgt with rfl | ⟨i, hi, heq⟩
    · exact Nat.zero_le _
    · have hi_lt := (hle_iff i hi).mp (by rw [heq]; exact Nat.le_refl _)
      have hi_le := (htr.2.2.2.2.2.1 i hi).2.2.2.2; rw [heq] at hi_le
      exact Nat.le_trans hi_le hi_lt
  have hpop_or : ∀ v, (∃ i, te' ≤ i ∧ i < te ∧
      (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 = v) ∨
      (∀ i, te' ≤ i → i < te → (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 ≠ v) := fun v =>
    (Classical.em _).elim Or.inl fun h => Or.inr fun i h1 h2 heq => h ⟨i, h1, h2, heq⟩
  refine ⟨?_, hlvl', by rw [hte_eq]; exact hte'_le,
    fun i hi => htrl_eq i (Nat.lt_of_lt_of_le (hte_eq ▸ hi) hte'_le),
    fun i hi => by rw [hte_eq]; exact hle_iff i hi, fun v hv hgt => ?_⟩
  · dsimp only [DefK6TrailOk, DefK6TrailOkAt]; rw [hmv_n, hnv_n, hnc_n, hlvl', hte_eq, hinc']
    refine ⟨Nat.le_trans hte'_le htr.1, htlvl_le,
      fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun i hi => ?_,
      fun i j hij hj => ?_, fun v hv => ?_, fun i j hji hi => ?_, fun i hi => ?_, fun hne => ?_⟩
    · rcases hpop_or (l / 2) with ⟨i, hi1, hi2, heq⟩ | hp'
      · exact Or.inl (hcleared_l i hi1 hi2 l heq.symm)
      · rw [hkept_l (l / 2) (n_div2_lt hl) hp' l rfl]; exact htr.2.2.1 l hl
    · rcases hpop_or (l / 2) with ⟨i, hi1, hi2, heq⟩ | hp'
      · rw [hcleared_l i hi1 hi2 l heq.symm,
          hcleared_l i hi1 hi2 (l ^^^ 1) (by rw [fa1_nat_xor1_div2]; exact heq.symm)]; simp
      · rw [hkept_l (l / 2) (n_div2_lt hl) hp' l rfl,
          hkept_l (l / 2) (n_div2_lt hl) hp' (l ^^^ 1) (fa1_nat_xor1_div2 l)]
        exact htr.2.2.2.1 l hl
    · rcases hpop_or (l / 2) with ⟨i, hi1, hi2, heq⟩ | hp'
      · rw [hcleared_l i hi1 hi2 l heq.symm]
        refine ⟨fun h => absurd rfl h, fun ⟨j, hj, hj_eq⟩ => ?_⟩
        rw [htrl_eq j (Nat.lt_of_lt_of_le hj hte'_le)] at hj_eq
        exact absurd (hj_eq.trans heq.symm)
          (htr.2.2.2.2.2.2.1 j i (Nat.lt_of_lt_of_le hj hi1) hi2).1
      · rw [hkept_l (l / 2) (n_div2_lt hl) hp' l rfl]
        refine ⟨fun hnz => ?_, fun ⟨i, hi, hi_eq⟩ => ?_⟩
        · rcases (htr.2.2.2.2.1 l hl).mp hnz with ⟨i, hi, hi_eq⟩
          have hi_lt : i < te' := Classical.byContradiction fun hlt =>
            hp' i (Nat.le_of_not_lt hlt) hi hi_eq
          exact ⟨i, hi_lt, by rw [htrl_eq i hi]; exact hi_eq⟩
        · have hi_te := Nat.lt_of_lt_of_le hi hte'_le; rw [htrl_eq i hi_te] at hi_eq
          exact (htr.2.2.2.2.1 l hl).mpr ⟨i, hi_te, hi_eq⟩
    · have hi_te := Nat.lt_of_lt_of_le hi hte'_le; rw [htrl_eq i hi_te]
      have hi0 := htr.2.2.2.2.2.1 i hi_te; have hnp := hnot_pop_of_lt i hi
      have hdv := n_div2_lt hi0.1
      rw [hkept_l _ hdv hnp _ rfl, hkept_l _ hdv hnp _ (fa1_nat_xor1_div2 _), (hkept _ hdv hnp).1]
      exact ⟨hi0.1, hi0.2.1, hi0.2.2.1, (hle_iff i hi_te).mpr hi, hi0.2.2.2.2⟩
    · have hi_te' := Nat.lt_trans hij hj
      have hi_te := Nat.lt_of_lt_of_le hi_te' hte'_le; have hj_te := Nat.lt_of_lt_of_le hj hte'_le
      rw [htrl_eq i hi_te, htrl_eq j hj_te]
      rw [(hkept _ (n_div2_lt (htr.2.2.2.2.2.1 i hi_te).1) (hnot_pop_of_lt i hi_te')).1,
        (hkept _ (n_div2_lt (htr.2.2.2.2.2.1 j hj_te).1) (hnot_pop_of_lt j hj)).1]
      exact htr.2.2.2.2.2.2.1 i j hij hj_te
    · rcases hpop_or v with ⟨i, hi1, hi2, heq⟩ | hp'
      · have hc := hcleared i hi1 hi2; rw [← heq]; exact fun _ => ⟨hc.1, hc.2.1⟩
      · have hk := hkept v hv hp'; rw [hk.2.2.1, hk.1, hk.2.1]; exact htr.2.2.2.2.2.2.2.1 v hv
    · have hi_te := Nat.lt_of_lt_of_le hi hte'_le; have hj_te' := Nat.lt_trans hji hi
      have hj_te := Nat.lt_of_lt_of_le hj_te' hte'_le; rw [htrl_eq i hi_te, htrl_eq j hj_te]
      have hki := hkept _ (n_div2_lt (htr.2.2.2.2.2.1 i hi_te).1) (hnot_pop_of_lt i hi)
      have hkj := hkept _ (n_div2_lt (htr.2.2.2.2.2.1 j hj_te).1) (hnot_pop_of_lt j hj_te')
      rw [hki.1, hkj.1, hki.2.1]; exact htr.2.2.2.2.2.2.2.2.1 i j hji hi_te
    · have hi_te := Nat.lt_of_lt_of_le hi hte'_le; rw [htrl_eq i hi_te]
      have hki := hkept _ (n_div2_lt (htr.2.2.2.2.2.1 i hi_te).1) (hnot_pop_of_lt i hi)
      rw [hki.1, hki.2.1]
      rcases htr.2.2.2.2.2.2.2.2.2.1 i hi_te with hdec | ⟨hrlt, ⟨k, hk, hlk⟩, hoth⟩
      · exact Or.inl hdec
      · refine Or.inr ⟨hrlt, ⟨k, by rw [hsz_eq _ hrlt]; exact hk,
          by rw [hlit_eq _ hrlt k hk]; exact hlk⟩, fun k hk hne' => ?_⟩
        rw [hsz_eq _ hrlt] at hk; rw [hlit_eq _ hrlt k hk] at hne' ⊢
        rcases hoth k hk hne' with ⟨j, hji, hj⟩
        exact ⟨j, hji, by rw [htrl_eq j (Nat.lt_trans hji hi_te)]; exact hj⟩
    · have ⟨hielt, hiall⟩ := htr.2.2.2.2.2.2.2.2.2.2 hne
      refine ⟨hielt, fun k hk => ?_⟩; rw [hsz_eq _ hielt] at hk; rw [hlit_eq _ hielt k hk]
      rcases hiall k hk with ⟨i, hi, hti, hl0⟩
      have hdv : dk6Lit scr (scr[fkhIncons]?.getD 0xFFFFFFFF#32).toNat k / 2 =
          (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 := by rw [hti, fa1_nat_xor1_div2]
      have hi_lt : i < te' := (hle_iff i hi).mp (by rw [← hdv, hl0]; exact Nat.zero_le _)
      refine ⟨i, hi_lt, by rw [htrl_eq i hi]; exact hti, ?_⟩
      rw [hdv, (hkept _ (n_div2_lt (htr.2.2.2.2.2.1 i hi).1) (hnot_pop_of_lt i hi_lt)).1, ← hdv]
      exact hl0
  · have hnz : scr[4224 + 9 * mv + 2 * v]?.getD 0#32 ≠ 0#32 := fun h0 => by
      have h1 := (htr.2.2.2.2.2.2.2.1 v hv h0).1; rw [h1] at hgt; simp at hgt
    rcases (htr.2.2.2.2.1 (2 * v) (n_mul2_lt hv)).mp hnz with ⟨i, hi, hi_eq⟩
    have hv_eq := hi_eq.trans (n_mul2_div2 v)
    have hi_ge : te' ≤ i := Classical.byContradiction fun hlt =>
      Nat.not_le_of_lt hgt (hv_eq ▸ (hle_iff i hi).mpr (Nat.lt_of_not_le hlt))
    exact ⟨hcleared_l i hi_ge hi (2 * v) ((n_mul2_div2 v).trans hv_eq.symm), by
      have h1 := hcleared_l i hi_ge hi (2 * v + 1) ((n_mul2_add1_div2 v).trans hv_eq.symm)
      simpa [Nat.add_assoc] using h1⟩

/-- Pure `D7b` level-0 learned unit creation lemma: appending learned unit clause `nc = [lit]`
with antecedents `[rsn_cid, orsn_1, ...]` preserves `FidK6BufOk`, `DefK6ClausesOk`, `DefK6UnitsOk`,
`DefK6WatchesOk`, `DefK6TrailOkAt scr 0`, `DefK6FlagsClean`, and yields
`DefK6AssignPre scr1 lit nc`. -/
public theorem dk6_assign_lvl0_unit_ok {scr scr1 : List (BitVec 32)} {lit rsn_cid : BitVec 32}
    {nant : Nat}
    (hok : FidK6BufOk scr) (hpre : DefK6AssignPre scr lit rsn_cid)
    (hlvl0 : scr[fkhLvl]?.getD 0#32 = 0#32)
    (hrsn_ne : rsn_cid ≠ 0xFFFFFFFF#32)
    (hnc_lt : (scr[fkhNc]?.getD 0#32).toNat < 4 * (scr[fkhMaxV]?.getD 0#32).toNat)
    (hnant_pos : 1 ≤ nant)
    (hnant_fit : (scr[fkhAlen]?.getD 0#32).toNat + 1 + nant ≤ (scr[fkhAcap]?.getD 0#32).toNat)
    (hlen : scr1.length = scr.length)
    (hpres : ∀ idx < scr.length,
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      let nc := (scr[fkhNc]?.getD 0#32).toNat
      let off := (scr[fkhAlen]?.getD 0#32).toNat
      let nu := (scr[fkhNunits]?.getD 0#32).toNat
      idx ≠ fkhNc → idx ≠ fkhTicks → idx ≠ fkhAlen → idx ≠ fkhNunits →
      idx ≠ 4224 + 29 * mv + nc → idx ≠ 4224 + 33 * mv + nc → idx ≠ 4224 + 37 * mv + nc →
      idx ≠ 4224 + 41 * mv + nu → idx < 4224 + 47 * mv + off →
      scr1[idx]? = scr[idx]?)
    (hnc1 : scr1[fkhNc]?.getD 0#32 = scr[fkhNc]?.getD 0#32 + 1#32)
    (halen1 : scr1[fkhAlen]?.getD 0#32 = scr[fkhAlen]?.getD 0#32 + BitVec.ofNat 32 (1 + nant))
    (hoff1 : scr1[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat +
      (scr[fkhNc]?.getD 0#32).toNat]?.getD 0#32 = scr[fkhAlen]?.getD 0#32)
    (hmeta1 : scr1[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat +
      (scr[fkhNc]?.getD 0#32).toNat]?.getD 0#32 = 1#32 ||| 0x40000000#32)
    (haux1 : scr1[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat +
      (scr[fkhNc]?.getD 0#32).toNat]?.getD 0#32 = BitVec.ofNat 32 nant)
    (hlit1 : scr1[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat +
      (scr[fkhAlen]?.getD 0#32).toNat]?.getD 0#32 = lit)
    (hant0 : scr1[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat +
      (scr[fkhAlen]?.getD 0#32).toNat + 1]?.getD 0#32 = rsn_cid)
    (hant_lt : ∀ j < nant,
      (scr1[4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat +
        (scr[fkhAlen]?.getD 0#32).toNat + 1 + j]?.getD 0#32).toNat <
        (scr[fkhNc]?.getD 0#32).toNat)
    (hant_cov : ∀ k < dk6Sz scr rsn_cid.toNat, dk6Lit scr rsn_cid.toNat k ≠ lit.toNat →
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      let ol := dk6Lit scr rsn_cid.toNat k
      let orsn := scr[4224 + mv + ol / 2]?.getD 0xFFFFFFFF#32
      orsn.toNat < (scr[fkhNc]?.getD 0#32).toNat ∧ dk6Sz scr orsn.toNat = 1 ∧
      ∃ j < nant,
        scr1[4224 + 47 * mv + (scr[fkhAlen]?.getD 0#32).toNat + 1 + j]?.getD 0#32 = orsn)
    (hnu1 :
      (scr1[fkhNunits]? = scr[fkhNunits]?) ∨
      ((scr[fkhNunits]?.getD 0#32).toNat < 2 * (scr[fkhMaxV]?.getD 0#32).toNat ∧
       scr1[fkhNunits]?.getD 0#32 = scr[fkhNunits]?.getD 0#32 + 1#32 ∧
       scr1[4224 + 41 * (scr[fkhMaxV]?.getD 0#32).toNat +
         (scr[fkhNunits]?.getD 0#32).toNat]?.getD 0#32 = scr[fkhNc]?.getD 0#32)) :
    FidK6BufOk scr1 ∧ DefK6AssignPre scr1 lit (scr[fkhNc]?.getD 0#32) := by
  have hmv_lo := fidK6BufOk_mv_lo hok
  have hmv_hi := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok
  have hlen_lt := fidK6BufOk_len_lt hok
  have hcl := hpre.1; have hu := hpre.2.1; have hw := hpre.2.2.1; have hfl := hpre.2.2.2.1
  have htr : DefK6TrailOkAt scr 0 := by simpa [hrsn_ne] using hpre.2.2.2.2.1
  have hlit_lt := hpre.2.2.2.2.2.1; have hlit_un := hpre.2.2.2.2.2.2.1
  have hrsn_ok : rsn_cid.toNat < (scr[fkhNc]?.getD 0#32).toNat ∧
      (∃ k < dk6Sz scr rsn_cid.toNat, dk6Lit scr rsn_cid.toNat k = lit.toNat) ∧
      ∀ k < dk6Sz scr rsn_cid.toNat, dk6Lit scr rsn_cid.toNat k ≠ lit.toNat →
        ∃ j < (scr[fkhTrlEnd]?.getD 0#32).toNat,
          (scr[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat =
            dk6Lit scr rsn_cid.toNat k ^^^ 1 := by
    rcases hpre.2.2.2.2.2.2.2 with ⟨h1, _⟩ | ⟨_, h2, h3, h4⟩
    · exact absurd h1 hrsn_ne
    · exact ⟨h2, h3, h4⟩
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nc := (scr[fkhNc]?.getD 0#32).toNat
  let off := (scr[fkhAlen]?.getD 0#32).toNat
  have hmv_pos : 0 < mv := Nat.lt_of_lt_of_le (by decide : 0 < 256) hmv_lo
  have hnu_lt4 : (scr[fkhNunits]?.getD 0#32).toNat < 4 * mv :=
    Nat.lt_of_le_of_lt hu.1 (Nat.mul_lt_mul_of_pos_right (by decide : 2 < 4) hmv_pos)
  have hhdr : ∀ idx, decide (idx < 4224) = true → idx ≠ fkhNc → idx ≠ fkhTicks → idx ≠ fkhAlen →
      idx ≠ fkhNunits → scr1[idx]? = scr[idx]? := fun idx hi h1 h2 h3 h4 =>
    have hi' := of_decide_eq_true hi
    hpres idx (k_hdr_lt hfit hi) h1 h2 h3 h4 (k_hdr_ne_reg hi') (k_hdr_ne_reg hi')
      (k_hdr_ne_reg hi') (k_hdr_ne_reg hi')
      (Nat.lt_of_lt_of_le hi' (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  have hmv1 := hhdr fkhMaxV rfl (by decide) (by decide) (by decide) (by decide)
  have hnv1 := hhdr fkhNv rfl (by decide) (by decide) (by decide) (by decide)
  have honc1 := hhdr fkhOrigNc rfl (by decide) (by decide) (by decide) (by decide)
  have hlvl1 := hhdr fkhLvl rfl (by decide) (by decide) (by decide) (by decide)
  have hte1 := hhdr fkhTrlEnd rfl (by decide) (by decide) (by decide) (by decide)
  have hinc1 := hhdr fkhIncons rfl (by decide) (by decide) (by decide) (by decide)
  have hacap1 := hhdr fkhAcap rfl (by decide) (by decide) (by decide) (by decide)
  have hmv_n : (scr1[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hmv1]
  have hnc_lt32 : nc + 1 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hnc_lt)
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hmv_hi) (by decide))
  have hnc_n : (scr1[fkhNc]?.getD 0#32).toNat = nc + 1 := by rw [hnc1, fa1_bv32_add1 hnc_lt32]
  have hacap_lt32 : (scr[fkhAcap]?.getD 0#32).toNat < 2 ^ 32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hfit) hlen_lt) (by decide)
  have hoff1n_lt32 : off + (1 + nant) < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.add_assoc off 1 nant ▸ hnant_fit) hacap_lt32
  have h1n_lt32 : 1 + nant < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left _ off) hoff1n_lt32
  have hnant_lt32 : nant < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left nant 1) h1n_lt32
  have halen_n : (scr1[fkhAlen]?.getD 0#32).toNat = off + 1 + nant := by
    rw [halen1, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1n_lt32,
      Nat.mod_eq_of_lt hoff1n_lt32, Nat.add_assoc]
  have hpres_ge : ∀ idx, 4224 ≤ idx → idx < scr.length → idx ≠ 4224 + 29 * mv + nc →
      idx ≠ 4224 + 33 * mv + nc → idx ≠ 4224 + 37 * mv + nc →
      idx ≠ 4224 + 41 * mv + (scr[fkhNunits]?.getD 0#32).toNat → idx < 4224 + 47 * mv + off →
      scr1[idx]? = scr[idx]? := fun idx hge hlt =>
    hpres idx hlt (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hge))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hge))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hge))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hge))
  have hcl_old : ∀ cid < nc,
      scr1[4224 + 29 * mv + cid]? = scr[4224 + 29 * mv + cid]? ∧
      scr1[4224 + 33 * mv + cid]? = scr[4224 + 33 * mv + cid]? ∧
      scr1[4224 + 37 * mv + cid]? = scr[4224 + 37 * mv + cid]? := fun cid hcid => by
    have h4 : cid < 4 * mv := Nat.lt_trans hcid hnc_lt
    have hne : cid ≠ nc := Nat.ne_of_lt hcid
    exact ⟨hpres_ge _ k_ge4224 (k_reg_lt_len 29 4 h4 hfit rfl) (k_reg_same_ne hne)
      (k_reg_ne_lo 29 4 33 h4 rfl) (k_reg_ne_lo 29 4 37 h4 rfl) (k_reg_ne_lo 29 4 41 h4 rfl)
      (k_reg_lt_reg 29 4 47 h4 rfl),
      hpres_ge _ k_ge4224 (k_reg_lt_len 33 4 h4 hfit rfl) (k_reg_ne_hi 29 4 33 hnc_lt rfl)
        (k_reg_same_ne hne) (k_reg_ne_lo 33 4 37 h4 rfl) (k_reg_ne_lo 33 4 41 h4 rfl)
        (k_reg_lt_reg 33 4 47 h4 rfl),
      hpres_ge _ k_ge4224 (k_reg_lt_len 37 4 h4 hfit rfl) (k_reg_ne_hi 29 4 37 hnc_lt rfl)
        (k_reg_ne_hi 33 4 37 hnc_lt rfl) (k_reg_same_ne hne) (k_reg_ne_lo 37 4 41 h4 rfl)
        (k_reg_lt_reg 37 4 47 h4 rfl)⟩
  have har_old : ∀ k < off, scr1[4224 + 47 * mv + k]? = scr[4224 + 47 * mv + k]? := fun k hk =>
    hpres_ge _ k_ge4224 (k_ar_lt_len (Nat.lt_of_lt_of_le hk hok.2.2.2.2.2.1) hfit)
      (k_reg_ne_hi 29 4 47 hnc_lt rfl) (k_reg_ne_hi 33 4 47 hnc_lt rfl)
      (k_reg_ne_hi 37 4 47 hnc_lt rfl) (k_reg_ne_hi 41 4 47 hnu_lt4 rfl) (Nat.add_lt_add_left hk _)
  have hsz_old : ∀ cid < nc, dk6Sz scr1 cid = dk6Sz scr cid := fun cid hcid => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv_n, (hcl_old cid hcid).2.1]
  have hoff_old : ∀ cid < nc, dk6Off scr1 cid = dk6Off scr cid := fun cid hcid => by
    dsimp only [dk6Off]; rw [hmv_n, (hcl_old cid hcid).1]
  have hmeta_old : ∀ cid < nc, dk6Meta scr1 cid = dk6Meta scr cid := fun cid hcid => by
    dsimp only [dk6Meta]; rw [hmv_n, (hcl_old cid hcid).2.1]
  have haux_old : ∀ cid < nc, dk6Aux scr1 cid = dk6Aux scr cid := fun cid hcid => by
    dsimp only [dk6Aux]; rw [hmv_n, (hcl_old cid hcid).2.2]
  have hend_old : ∀ cid < nc, dk6End scr1 cid = dk6End scr cid := fun cid hcid => by
    dsimp only [dk6End]; rw [hoff_old cid hcid, hsz_old cid hcid, hmeta_old cid hcid,
      haux_old cid hcid]
  have hlit_old : ∀ cid < nc, ∀ k < dk6Sz scr cid, dk6Lit scr1 cid k = dk6Lit scr cid k :=
    fun cid hcid k hk => by
      dsimp only [dk6Lit]; rw [hmv_n, hoff_old cid hcid, Nat.add_assoc]
      exact congrArg (fun o => (o.getD 0#32).toNat)
        (har_old _ (dk6_off_add_lt_of_end (hcl.2.2.1 cid hcid).1 hk))
  have hant_old : ∀ cid < nc, dk6IsLrn scr cid → ∀ j < dk6Aux scr cid,
      dk6Ant scr1 cid j = dk6Ant scr cid j := fun cid hcid hlrn j hj => by
    dsimp only [dk6Ant]
    rw [hmv_n, hoff_old cid hcid, hsz_old cid hcid, Nat.add_assoc, Nat.add_assoc]
    exact congrArg (fun o => (o.getD 0#32).toNat)
      (har_old _ (Nat.add_assoc _ _ _ ▸ dk6_off_sz_add_lt_of_end (hcl.2.2.1 cid hcid).1 hlrn hj))
  have hsat_old : ∀ cid < nc, ∀ β, dk6Sat β scr1 cid ↔ dk6Sat β scr cid := fun cid hcid β => by
    simp only [dk6Sat, hsz_old cid hcid]
    exact exists_congr fun k => and_congr_right fun hk => by rw [hlit_old cid hcid k hk]
  have hnew_off : dk6Off scr1 nc = off := by dsimp only [dk6Off]; rw [hmv_n, hoff1]
  have hnew_meta : dk6Meta scr1 nc = (1#32 ||| 0x40000000#32) := by
    dsimp only [dk6Meta]; rw [hmv_n, hmeta1]
  have hnew_sz : dk6Sz scr1 nc = 1 := by dsimp only [dk6Sz]; rw [hnew_meta]; decide
  have hnew_aux : dk6Aux scr1 nc = nant := by
    dsimp only [dk6Aux]; rw [hmv_n, haux1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnant_lt32]
  have hnew_lrn : dk6IsLrn scr1 nc := by dsimp only [dk6IsLrn]; rw [hnew_meta]; decide
  have hnew_end : dk6End scr1 nc = off + 1 + nant := by
    dsimp only [dk6End]; rw [hnew_off, hnew_sz, hnew_meta, hnew_aux]
    have hne : ((1#32 ||| 0x40000000#32) &&& 0x40000000#32) ≠ 0#32 := by decide
    split
    · rfl
    · exact absurd hne ‹_›
  have hnew_lit0 : dk6Lit scr1 nc 0 = lit.toNat := by
    dsimp only [dk6Lit]; rw [hmv_n, hnew_off, Nat.add_zero, hlit1]
  have hnc_ne_inv : scr[fkhNc]?.getD 0#32 ≠ 0xFFFFFFFF#32 := fun h => by
    have h1 : nc = 0xFFFFFFFF := by dsimp only [nc]; rw [h]; decide
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hnc_lt
      (Nat.le_trans (Nat.mul_le_mul_left 4 hmv_hi) (by decide))) h1
  have hbuf1 : FidK6BufOk scr1 := by
    dsimp only [FidK6BufOk]
    rw [hmv_n, hnc_n, halen_n, hacap1, hlen]
    refine ⟨hmv_lo, hmv_hi, hfit, hlen_lt, hnc_lt, hnant_fit, fun cid hcid => ?_⟩
    by_cases hlt : cid < nc
    · rw [(hcl_old cid hlt).1, (hcl_old cid hlt).2.1, (hcl_old cid hlt).2.2]
      exact hok.2.2.2.2.2.2 cid hlt
    · have heq : cid = nc := n_eq_of_lt_succ hcid hlt; subst heq
      rw [hoff1, hmeta1, haux1]
      have hsz1 : ((1#32 ||| 0x40000000#32) &&& 0xFFFF#32).toNat = 1 := by decide
      rw [hsz1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnant_lt32]
      exact ⟨Nat.le_trans (Nat.le_add_right _ _) hnant_fit, fun _ => hnant_fit⟩
  have hcl1 : DefK6ClausesOk scr1 := by
    dsimp only [DefK6ClausesOk]
    rw [hmv_n, hnv1, hnc_n, honc1, halen_n]
    refine ⟨hcl.1, Nat.le_succ_of_le hcl.2.1, fun cid hcid => ?_, fun c1 c2 h12 h2 => ?_⟩
    · by_cases hlt : cid < nc
      · have hci := hcl.2.2.1 cid hlt
        rw [hend_old cid hlt, hsz_old cid hlt]
        refine ⟨Nat.le_trans hci.1 (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _)),
          fun k hk => by rw [hlit_old cid hlt k hk]; exact hci.2.1 k hk, ?_, ?_⟩
        · dsimp only [dk6IsLrn]; rw [hmeta_old cid hlt]; exact hci.2.2.1
        · intro hlrn1
          have hlrn : dk6IsLrn scr cid := by
            dsimp only [dk6IsLrn] at hlrn1 ⊢; rwa [hmeta_old cid hlt] at hlrn1
          rw [haux_old cid hlt]
          refine ⟨fun j hj => by rw [hant_old cid hlt hlrn j hj]; exact (hci.2.2.2 hlrn).1 j hj,
            fun β hβ => ?_⟩
          rw [hsat_old cid hlt]
          apply (hci.2.2.2 hlrn).2 β
          intro j hj
          have hja := (hci.2.2.2 hlrn).1 j hj
          have := hβ j hj
          rwa [hant_old cid hlt hlrn j hj, hsat_old _ (Nat.lt_trans hja hlt)] at this
      · have heq : cid = nc := n_eq_of_lt_succ hcid hlt; subst heq
        rw [hnew_end, hnew_sz]
        refine ⟨Nat.le_refl _, fun k hk => by
          rw [Nat.lt_one_iff.mp hk, hnew_lit0]; exact hlit_lt, ?_, ?_⟩
        · exact ⟨fun h => absurd h (Nat.not_lt_of_ge hcl.2.1), fun h => absurd hnew_lrn h⟩
        · intro _
          rw [hnew_aux]
          refine ⟨fun j hj => by
            dsimp only [dk6Ant]; rw [hmv_n, hnew_off, hnew_sz]; exact hant_lt j hj,
            fun β hβ => ?_⟩
          have hrsn_sat : dk6Sat β scr rsn_cid.toNat := by
            have h0 := hβ 0 (Nat.lt_of_lt_of_le (by decide) hnant_pos)
            have hant0' : dk6Ant scr1 nc 0 = rsn_cid.toNat := by
              dsimp only [dk6Ant]; rw [hmv_n, hnew_off, hnew_sz, Nat.add_zero, hant0]
            rw [hant0', hsat_old _ hrsn_ok.1] at h0; exact h0
          rcases hrsn_sat with ⟨k, hk, hlk_t⟩
          by_cases heq_l : dk6Lit scr rsn_cid.toNat k = lit.toNat
          · exact ⟨0, by rw [hnew_sz]; exact Nat.zero_lt_one,
              by rw [hnew_lit0, ← heq_l]; exact hlk_t⟩
          · rcases hrsn_ok.2.2 k hk heq_l with ⟨ti, hti, htrl_ti⟩
            rcases hant_cov k hk heq_l with ⟨horsn_lt, horsn_sz, j, hj, hj_eq⟩
            have hj_sat := hβ j hj
            have hantj : dk6Ant scr1 nc j =
                (scr[4224 + mv + dk6Lit scr rsn_cid.toNat k / 2]?.getD 0xFFFFFFFF#32).toNat := by
              dsimp only [dk6Ant]; rw [hmv_n, hnew_off, hnew_sz, hj_eq]
            rw [hantj, hsat_old _ horsn_lt] at hj_sat
            rcases hj_sat with ⟨m, hm, hm_t⟩
            have hm0 : m = 0 := Nat.lt_one_iff.mp (horsn_sz ▸ hm); subst hm0
            have hti_lvl :
                (scr[4224 + (scr[4224 + 5 * mv + ti]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
                  0 := by
              have hle := (htr.2.2.2.2.2.1 ti hti).2.2.2.1
              rw [hlvl0] at hle; simp at hle; exact hle
            have hdv : (scr[4224 + 5 * mv + ti]?.getD 0#32).toNat / 2 =
                dk6Lit scr rsn_cid.toNat k / 2 := by rw [htrl_ti, fa1_nat_xor1_div2]
            rcases htr.2.2.2.2.2.2.2.2.2.1 ti hti with ⟨_, hpos⟩ | ⟨_, ⟨k0, hk0, hlk0⟩, _⟩
            · exact absurd hti_lvl (Nat.ne_of_gt hpos)
            · rw [hdv] at hk0 hlk0
              have hk0_0 : k0 = 0 := Nat.lt_one_iff.mp (horsn_sz ▸ hk0)
              rw [hk0_0] at hlk0
              rw [hlk0, htrl_ti, fa1_evalLitVal_xor1, hlk_t] at hm_t
              simp at hm_t
    · by_cases h2lt : c2 < nc
      · rw [hend_old c1 (Nat.lt_trans h12 h2lt), hoff_old c2 h2lt]
        exact hcl.2.2.2 c1 c2 h12 h2lt
      · have heq : c2 = nc := n_eq_of_lt_succ h2 h2lt; subst heq
        rw [hend_old c1 h12, hnew_off]
        exact (hcl.2.2.1 c1 h12).1
  have huni_old : ∀ ui < (scr[fkhNunits]?.getD 0#32).toNat,
      scr1[4224 + 41 * mv + ui]? = scr[4224 + 41 * mv + ui]? := fun ui hui => by
    have hui2 : ui < 2 * mv := Nat.lt_of_lt_of_le hui hu.1
    exact hpres_ge _ k_ge4224 (k_reg_lt_len 41 2 hui2 hfit rfl) (k_reg_ne_hi 29 4 41 hnc_lt rfl)
      (k_reg_ne_hi 33 4 41 hnc_lt rfl) (k_reg_ne_hi 37 4 41 hnc_lt rfl)
      (k_reg_same_ne (Nat.ne_of_lt hui)) (k_reg_lt_reg 41 2 47 hui2 rfl)
  have hu1 : DefK6UnitsOk scr1 := by
    rcases hnu1 with hnu_eq | ⟨hnu_lt, hnu_add, hnu_set⟩
    · exact dk6_units_congr hmv1 (by rw [hnc_n]; exact Nat.le_succ _) hnu_eq huni_old
        (fun cid hcid => by rw [(hcl_old cid hcid).2.1]) hu
    · dsimp only [DefK6UnitsOk]
      have hnu_lt32 : (scr[fkhNunits]?.getD 0#32).toNat + 1 < 2 ^ 32 :=
        Nat.lt_of_le_of_lt hnu_lt (Nat.lt_of_le_of_lt (n_mul2_le hmv_hi) (by decide))
      rw [hmv_n, hnc_n, hnu_add, fa1_bv32_add1 hnu_lt32]
      refine ⟨hnu_lt, fun ui hui => ?_⟩
      by_cases hlt : ui < (scr[fkhNunits]?.getD 0#32).toNat
      · rw [huni_old ui hlt]
        have ⟨hc_lt, hc_sz⟩ := hu.2 ui hlt
        exact ⟨Nat.lt_succ_of_lt hc_lt, by rw [hsz_old _ hc_lt]; exact hc_sz⟩
      · rw [n_eq_of_lt_succ hui hlt, hnu_set]; exact ⟨Nat.lt_succ_self nc, hnew_sz⟩
  have hlo_arr : ∀ idx < 4224 + 29 * mv, 4224 ≤ idx → scr1[idx]? = scr[idx]? := fun idx h1 h2 =>
    hpres_ge idx h2 (Nat.lt_of_lt_of_le h1 (Nat.le_trans (k_reg_ge_base 29 47 rfl) hfit))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 (k_reg_ge_base 29 33 rfl)))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 (k_reg_ge_base 29 37 rfl)))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 (k_reg_ge_base 29 41 rfl)))
      (Nat.lt_of_lt_of_le h1 (k_reg_ge_base 29 47 rfl))
  have hwt_arr : ∀ l < 2 * mv, scr1[4224 + 45 * mv + l]? = scr[4224 + 45 * mv + l]? :=
    fun l hl =>
      hpres_ge _ k_ge4224 (k_reg_lt_len 45 2 hl hfit rfl) (k_reg_ne_hi 29 4 45 hnc_lt rfl)
        (k_reg_ne_hi 33 4 45 hnc_lt rfl) (k_reg_ne_hi 37 4 45 hnc_lt rfl)
        (k_reg_ne_hi 41 4 45 hnu_lt4 rfl) (k_reg_lt_reg 45 2 47 hl rfl)
  have hw1 : DefK6WatchesOk scr1 := by
    rcases hw with ⟨chs, hch⟩
    refine ⟨chs, dk6_watches_congr hmv1 hnv1 (by rw [hnc_n]; exact Nat.le_succ _)
      (fun l hl => ⟨hlo_arr _ (k_reg_lt_base 11 2 29 (Nat.lt_of_lt_of_le hl (n_mul2_le hcl.1)) rfl)
        k_ge4224, hwt_arr l (Nat.lt_of_lt_of_le hl (n_mul2_le hcl.1))⟩)
      (fun w hw' => by
        have hw8 : w < 8 * mv :=
          Nat.lt_of_lt_of_le hw' (Nat.mul_assoc 2 4 mv ▸ n_mul2_le hok.2.2.2.2.1)
        exact ⟨hlo_arr _ (k_reg_lt_base 13 8 29 hw8 rfl) k_ge4224,
          hlo_arr _ (k_reg_lt_base 21 8 29 hw8 rfl) k_ge4224⟩)
      (fun cid hcid => ⟨hsz_old cid hcid, fun h2 =>
        ⟨hlit_old cid hcid 0 (Nat.lt_of_lt_of_le (by decide) h2),
         hlit_old cid hcid 1 (Nat.lt_of_lt_of_le (by decide) h2)⟩⟩) hch⟩
  have htr1 : DefK6TrailOkAt scr1 0 :=
    dk6_trail_congr hmv1 hnv1 (by rw [hnc_n]; exact Nat.le_succ _) hlvl1 hte1 hinc1
      (fun v hv => by
        have hv1 : v < mv := Nat.lt_of_lt_of_le hv hcl.1
        exact ⟨hlo_arr _ (Nat.add_zero _ ▸ k_reg0_lt_reg 29 (y := 0) hv1 rfl)
          (Nat.le_add_right _ _),
          hlo_arr _ (Nat.add_zero _ ▸ k_reg1_lt_reg 29 (y := 0) hv1 rfl) k_ge4224⟩)
      (fun i hi => hlo_arr _ (k_reg_lt_base 5 1 29
        (k_mul1 (Nat.lt_of_lt_of_le hi (Nat.le_trans htr.1 hcl.1))) rfl) k_ge4224)
      (fun l hl => hlo_arr _ (k_reg_lt_base 9 2 29 (Nat.lt_of_lt_of_le hl (n_mul2_le hcl.1)) rfl)
        k_ge4224)
      (fun cid hcid => ⟨hsz_old cid hcid, fun j hj => ⟨j, hj, hlit_old cid hcid j hj⟩,
        fun l ⟨m, hm, hlm⟩ => ⟨m, by rw [hsz_old cid hcid]; exact hm,
          by rw [hlit_old cid hcid m hm]; exact hlm⟩⟩) htr
  have hfl1 : DefK6FlagsClean scr1 :=
    dk6_flagsClean_congr hmv1 hnv1 (fun v hv => by
      rw [hlo_arr _ (k_reg_lt_base 6 1 29 (k_mul1 (Nat.lt_of_lt_of_le hv hcl.1)) rfl) k_ge4224])
      hfl
  refine ⟨hbuf1, hcl1, hu1, hw1, hfl1, by simpa [hnc_ne_inv] using htr1,
    by rw [hnv1]; exact hlit_lt,
    by rw [hmv_n, hlo_arr _ (k_reg_lt_base 9 2 29
      (Nat.lt_of_lt_of_le hlit_lt (n_mul2_le hcl.1)) rfl) k_ge4224]; exact hlit_un,
    Or.inr ⟨hnc_ne_inv, by rw [hnc_n]; exact Nat.lt_succ_self nc,
      ⟨0, by rw [hnew_sz]; exact Nat.zero_lt_one, hnew_lit0⟩, fun k hk hne => by
        rw [hnew_sz] at hk; rw [Nat.lt_one_iff.mp hk] at hne; exact absurd hnew_lit0 hne⟩⟩

/-- Pure commit lemma for `kissat_def_kitten_assign`: given `DefK6AssignPre scr lit rsn_cid`,
setting `vals[lit] := 1`, `vals[lit^1] := 2`, `lvl[v] := FKH_LVL`, `rsn[v] := rsn_cid`,
`trl[te] := lit`, `FKH_TRL_END := te + 1`, updating `FKH_UNASS`, and updating `flags[v]` bit 0
produces `DefK6Inv scr'`. -/
public theorem dk6_assign_commit_ok {scr scr' : List (BitVec 32)} {lit rsn_cid : BitVec 32}
    (hok : FidK6BufOk scr) (hpre : DefK6AssignPre scr lit rsn_cid)
    (hlen : scr'.length = scr.length)
    (hpres : ∀ idx < scr.length,
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      let v := lit.toNat / 2
      let te := (scr[fkhTrlEnd]?.getD 0#32).toNat
      idx ≠ fkhTrlEnd → idx ≠ fkhUnass →
      idx ≠ 4224 + v → idx ≠ 4224 + mv + v → idx ≠ 4224 + 5 * mv + te →
      idx ≠ 4224 + 6 * mv + v → idx ≠ 4224 + 9 * mv + lit.toNat →
      idx ≠ 4224 + 9 * mv + (lit.toNat ^^^ 1) →
      scr'[idx]? = scr[idx]?)
    (hv1 : scr'[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + lit.toNat]?.getD 0#32 = 1#32)
    (hv2 : scr'[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + (lit.toNat ^^^ 1)]?.getD 0#32 = 2#32)
    (hlv : scr'[4224 + lit.toNat / 2]?.getD 0#32 = scr[fkhLvl]?.getD 0#32)
    (hrs : scr'[4224 + (scr[fkhMaxV]?.getD 0#32).toNat + lit.toNat / 2]? = some rsn_cid)
    (htr_w : scr'[4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat +
      (scr[fkhTrlEnd]?.getD 0#32).toNat]?.getD 0#32 = lit)
    (hte' : scr'[fkhTrlEnd]?.getD 0#32 = scr[fkhTrlEnd]?.getD 0#32 + 1#32)
    (hfl_bit2 :
      (scr'[4224 + 6 * (scr[fkhMaxV]?.getD 0#32).toNat + lit.toNat / 2]?.getD 0#32 &&& 2#32) =
      (scr[4224 + 6 * (scr[fkhMaxV]?.getD 0#32).toNat + lit.toNat / 2]?.getD 0#32 &&& 2#32)) :
    DefK6Inv scr' := by
  have hmv_hi := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok
  have hcl := hpre.1; have hu := hpre.2.1; have hw := hpre.2.2.1; have hfl := hpre.2.2.2.1
  have htr := hpre.2.2.2.2.1; have hlit_lt := hpre.2.2.2.2.2.1
  have hlit_un := hpre.2.2.2.2.2.2.1; have hrsn_c := hpre.2.2.2.2.2.2.2
  have hte_lt_nv := dk6_te_lt_nv_of_unass htr hlit_lt hlit_un
  have hnv_le := hcl.1
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nv := (scr[fkhNv]?.getD 0#32).toNat
  let te := (scr[fkhTrlEnd]?.getD 0#32).toNat
  have hlv_mv : lit.toNat / 2 < mv := Nat.lt_of_lt_of_le (n_div2_lt hlit_lt) hnv_le
  have hte_mv : te < mv := Nat.lt_of_lt_of_le hte_lt_nv hnv_le
  have hlit_2mv : lit.toNat < 2 * mv := Nat.lt_of_lt_of_le hlit_lt (n_mul2_le hnv_le)
  have hxor_2mv : lit.toNat ^^^ 1 < 2 * mv := fa1_nat_xor1_lt hlit_2mv
  have hhdr : ∀ idx, decide (idx < 4224) = true → idx ≠ fkhTrlEnd → idx ≠ fkhUnass →
      scr'[idx]? = scr[idx]? := fun idx hlt h1 h2 =>
    have hlt' := of_decide_eq_true hlt
    hpres idx (k_hdr_lt hfit hlt) h1 h2
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt' (Nat.le_add_right _ _)))
      (k_hdr_ne_reg hlt') (k_hdr_ne_reg hlt') (k_hdr_ne_reg hlt')
      (k_hdr_ne_reg hlt') (k_hdr_ne_reg hlt')
  have hpres_ge : ∀ idx, 4224 ≤ idx → idx < scr.length → idx ≠ 4224 + lit.toNat / 2 →
      idx ≠ 4224 + mv + lit.toNat / 2 → idx ≠ 4224 + 5 * mv + te →
      idx ≠ 4224 + 6 * mv + lit.toNat / 2 → idx ≠ 4224 + 9 * mv + lit.toNat →
      idx ≠ 4224 + 9 * mv + (lit.toNat ^^^ 1) → scr'[idx]? = scr[idx]? := fun idx hge hlt =>
    hpres idx hlt (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hge))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hge))
  have hhi11 : ∀ idx, 4224 + 11 * mv ≤ idx → idx < scr.length → scr'[idx]? = scr[idx]? :=
    fun idx h1 h2 =>
      hpres_ge idx (Nat.le_trans (Nat.le_add_right _ _) h1) h2
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le
          (Nat.add_zero _ ▸ k_reg0_lt_reg 11 (y := 0) hlv_mv rfl) h1))
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le
          (Nat.add_zero _ ▸ k_reg1_lt_reg 11 (y := 0) hlv_mv rfl) h1))
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base 5 1 11 (k_mul1 hte_mv) rfl) h1))
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base 6 1 11 (k_mul1 hlv_mv) rfl) h1))
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base 9 2 11 hlit_2mv rfl) h1))
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base 9 2 11 hxor_2mv rfl) h1))
  have hmv' := hhdr fkhMaxV rfl (by decide) (by decide)
  have hnv' := hhdr fkhNv rfl (by decide) (by decide)
  have hnc' := hhdr fkhNc rfl (by decide) (by decide)
  have honc' := hhdr fkhOrigNc rfl (by decide) (by decide)
  have hlvl' := hhdr fkhLvl rfl (by decide) (by decide)
  have hinc' := hhdr fkhIncons rfl (by decide) (by decide)
  have halen' := hhdr fkhAlen rfl (by decide) (by decide)
  have hacap' := hhdr fkhAcap rfl (by decide) (by decide)
  have hnu' := hhdr fkhNunits rfl (by decide) (by decide)
  have hmv_n : (scr'[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hmv']
  have hnv_n : (scr'[fkhNv]?.getD 0#32).toNat = nv := by rw [hnv']
  have hnc_n : (scr'[fkhNc]?.getD 0#32).toNat = (scr[fkhNc]?.getD 0#32).toNat := by rw [hnc']
  have hte_n : (scr'[fkhTrlEnd]?.getD 0#32).toNat = te + 1 := by
    rw [hte', fa1_bv32_add1 (Nat.lt_of_le_of_lt hte_mv (Nat.lt_of_le_of_lt hmv_hi (by decide)))]
  have hcl_eq : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
      scr'[4224 + 29 * mv + cid]? = scr[4224 + 29 * mv + cid]? ∧
      scr'[4224 + 33 * mv + cid]? = scr[4224 + 33 * mv + cid]? ∧
      scr'[4224 + 37 * mv + cid]? = scr[4224 + 37 * mv + cid]? := fun cid h => by
    have h4 : cid < 4 * mv := Nat.lt_of_lt_of_le h hok.2.2.2.2.1
    exact ⟨hhi11 _ (k_reg_ge_base 11 29 rfl) (k_reg_lt_len 29 4 h4 hfit rfl),
      hhi11 _ (k_reg_ge_base 11 33 rfl) (k_reg_lt_len 33 4 h4 hfit rfl),
      hhi11 _ (k_reg_ge_base 11 37 rfl) (k_reg_lt_len 37 4 h4 hfit rfl)⟩
  have har_eq : ∀ k < (scr[fkhAlen]?.getD 0#32).toNat,
      scr'[4224 + 47 * mv + k]? = scr[4224 + 47 * mv + k]? := fun k hk =>
    hhi11 _ (k_reg_ge_base 11 47 rfl) (k_ar_lt_len (Nat.lt_of_lt_of_le hk hok.2.2.2.2.2.1) hfit)
  have hsz_eq : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, dk6Sz scr' cid = dk6Sz scr cid :=
    fun cid h => by dsimp only [dk6Sz, dk6Meta]; rw [hmv_n, (hcl_eq cid h).2.1]
  have hlit_eq : ∀ cid < (scr[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scr cid,
      dk6Lit scr' cid k = dk6Lit scr cid k := fun cid h k hk => by
    dsimp only [dk6Lit]; rw [hmv_n, show dk6Off scr' cid = dk6Off scr cid from by
      dsimp only [dk6Off]; rw [hmv_n, (hcl_eq cid h).1], Nat.add_assoc]
    exact congrArg (fun o => (o.getD 0#32).toNat)
      (har_eq _ (dk6_off_add_lt_of_end (hcl.2.2.1 cid h).1 hk))
  have hbuf' : FidK6BufOk scr' :=
    fidK6BufOk_of_pres hok hlen hmv' hnc' halen' hacap' fun cid h =>
      ⟨(hcl_eq cid h).1, by rw [(hcl_eq cid h).2.1], by rw [(hcl_eq cid h).2.1], (hcl_eq cid h).2.2⟩
  have hcl' : DefK6ClausesOk scr' := dk6_clauses_congr hmv' hnv' hnc' honc' halen' hcl_eq har_eq hcl
  have hu' : DefK6UnitsOk scr' :=
    dk6_units_congr hmv' (by rw [hnc_n]; exact Nat.le_refl _) hnu'
      (fun ui hui => hhi11 _ (k_reg_ge_base 11 41 rfl)
        (k_reg_lt_len 41 2 (Nat.lt_of_lt_of_le hui hu.1) hfit rfl))
      (fun cid h => by rw [(hcl_eq cid h).2.1]) hu
  have hw' : DefK6WatchesOk scr' := by
    rcases hw with ⟨chs, hch⟩
    refine ⟨chs, dk6_watches_congr hmv' hnv' (by rw [hnc_n]; exact Nat.le_refl _)
      (fun l hl => by
        have hl2 : l < 2 * mv := Nat.lt_of_lt_of_le hl (n_mul2_le hnv_le)
        exact ⟨hhi11 _ (k_reg_ge_base 11 11 rfl) (k_reg_lt_len 11 2 hl2 hfit rfl),
          hhi11 _ (k_reg_ge_base 11 45 rfl) (k_reg_lt_len 45 2 hl2 hfit rfl)⟩)
      (fun w hw' => by
        have hw8 : w < 8 * mv :=
          Nat.lt_of_lt_of_le hw' (Nat.mul_assoc 2 4 mv ▸ n_mul2_le hok.2.2.2.2.1)
        exact ⟨hhi11 _ (k_reg_ge_base 11 13 rfl) (k_reg_lt_len 13 8 hw8 hfit rfl),
          hhi11 _ (k_reg_ge_base 11 21 rfl) (k_reg_lt_len 21 8 hw8 hfit rfl)⟩)
      (fun cid h => ⟨hsz_eq cid h, fun h2 =>
        ⟨hlit_eq cid h 0 (Nat.lt_of_lt_of_le (by decide) h2),
         hlit_eq cid h 1 (Nat.lt_of_lt_of_le (by decide) h2)⟩⟩) hch⟩
  have hfl' : DefK6FlagsClean scr' := by
    refine dk6_flagsClean_congr hmv' hnv' (fun v hv => ?_) hfl
    by_cases hveq : v = lit.toNat / 2
    · subst hveq; exact hfl_bit2
    · have hv1 : v < 1 * mv := k_mul1 (Nat.lt_of_lt_of_le hv hnv_le)
      rw [hpres_ge (4224 + 6 * mv + v) k_ge4224 (k_reg_lt_len 6 1 hv1 hfit rfl)
        (Nat.ne_of_gt (k_reg0_lt_reg 6 hlv_mv rfl)) (Nat.ne_of_gt (k_reg1_lt_reg 6 hlv_mv rfl))
        (k_reg_ne_hi 5 1 6 (k_mul1 hte_mv) rfl) (k_reg_same_ne hveq)
        (k_reg_ne_lo 6 1 9 hv1 rfl) (k_reg_ne_lo 6 1 9 hv1 rfl)]
  have htrl_old : ∀ i < te, scr'[4224 + 5 * mv + i]? = scr[4224 + 5 * mv + i]? := fun i hi => by
    have hi1 : i < 1 * mv := k_mul1 (Nat.lt_trans hi hte_mv)
    exact hpres_ge _ k_ge4224 (k_reg_lt_len 5 1 hi1 hfit rfl)
      (Nat.ne_of_gt (k_reg0_lt_reg 5 hlv_mv rfl)) (Nat.ne_of_gt (k_reg1_lt_reg 5 hlv_mv rfl))
      (k_reg_same_ne (Nat.ne_of_lt hi)) (k_reg_ne_lo 5 1 6 hi1 rfl)
      (k_reg_ne_lo 5 1 9 hi1 rfl) (k_reg_ne_lo 5 1 9 hi1 rfl)
  have htrl_ne_v : ∀ i < te, (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 ≠ lit.toNat / 2 :=
    fun i hi heq => ((htr.2.2.2.2.1 lit.toNat hlit_lt).mpr ⟨i, hi, heq⟩) hlit_un
  have hvar_old : ∀ v < nv, v ≠ lit.toNat / 2 →
      scr'[4224 + v]? = scr[4224 + v]? ∧ scr'[4224 + mv + v]? = scr[4224 + mv + v]? :=
    fun v hv hne => by
      have hv_mv : v < mv := Nat.lt_of_lt_of_le hv hnv_le
      exact ⟨hpres_ge _ (Nat.le_add_right _ _)
        (Nat.lt_of_lt_of_le (k_reg0_lt_reg 47 hv_mv rfl) hfit)
        (k_reg_same_ne hne)
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hv_mv 4224) (Nat.le_add_right _ _)))
        (Nat.ne_of_lt (k_reg0_lt_reg 5 hv_mv rfl)) (Nat.ne_of_lt (k_reg0_lt_reg 6 hv_mv rfl))
        (Nat.ne_of_lt (k_reg0_lt_reg 9 hv_mv rfl)) (Nat.ne_of_lt (k_reg0_lt_reg 9 hv_mv rfl)),
       hpres_ge _ k_ge4224 (Nat.lt_of_lt_of_le (k_reg1_lt_reg 47 hv_mv rfl) hfit)
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlv_mv 4224) (Nat.le_add_right _ _)))
        (k_reg_same_ne hne) (Nat.ne_of_lt (k_reg1_lt_reg 5 hv_mv rfl))
        (Nat.ne_of_lt (k_reg1_lt_reg 6 hv_mv rfl)) (Nat.ne_of_lt (k_reg1_lt_reg 9 hv_mv rfl))
        (Nat.ne_of_lt (k_reg1_lt_reg 9 hv_mv rfl))⟩
  have hval_old : ∀ l < 2 * nv, l / 2 ≠ lit.toNat / 2 →
      scr'[4224 + 9 * mv + l]? = scr[4224 + 9 * mv + l]? := fun l hl hne => by
    have hl2 : l < 2 * mv := Nat.lt_of_lt_of_le hl (n_mul2_le hnv_le)
    exact hpres_ge _ k_ge4224 (k_reg_lt_len 9 2 hl2 hfit rfl)
      (Nat.ne_of_gt (k_reg0_lt_reg 9 hlv_mv rfl)) (Nat.ne_of_gt (k_reg1_lt_reg 9 hlv_mv rfl))
      (k_reg_ne_hi 5 1 9 (k_mul1 hte_mv) rfl) (k_reg_ne_hi 6 1 9 (k_mul1 hlv_mv) rfl)
      (k_reg_same_ne fun heq => hne (congrArg (· / 2) heq))
      (k_reg_same_ne fun heq => hne (by rw [heq, fa1_nat_xor1_div2]))
  have hlvl_le_te1 : (scr[fkhLvl]?.getD 0#32).toNat ≤ te + 1 := by
    have h2 := htr.2.1; split at h2
    · exact h2
    · exact Nat.le_succ_of_le h2
  have htr' : DefK6TrailOk scr' := by
    dsimp only [DefK6TrailOk, DefK6TrailOkAt]
    rw [hmv_n, hnv_n, hnc_n, hlvl', hte_n, hinc']
    refine ⟨hte_lt_nv, hlvl_le_te1, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun i hi => ?_,
      fun i j hij hj => ?_, fun v hv => ?_, fun i j hji hi => ?_, fun i hi => ?_,
      fun hne => ?_⟩
    · by_cases hdv : l / 2 = lit.toNat / 2
      · rcases n_eq_or_xor1 hdv with rfl | rfl
        · exact Or.inr (Or.inl hv1)
        · exact Or.inr (Or.inr hv2)
      · rw [hval_old l hl hdv]; exact htr.2.2.1 l hl
    · by_cases hdv : l / 2 = lit.toNat / 2
      · rcases n_eq_or_xor1 hdv with rfl | rfl
        · rw [hv1, hv2]; simp
        · rw [fa1_nat_xor1_inv, hv2, hv1]; simp
      · rw [hval_old l hl hdv, hval_old (l ^^^ 1) (fa1_nat_xor1_lt hl)
          (by rw [fa1_nat_xor1_div2]; exact hdv)]
        exact htr.2.2.2.1 l hl
    · by_cases hdv : l / 2 = lit.toNat / 2
      · constructor
        · intro _; exact ⟨te, Nat.lt_succ_self te, by rw [htr_w]; exact hdv.symm⟩
        · intro _; rcases n_eq_or_xor1 hdv with rfl | rfl
          · rw [hv1]; decide
          · rw [hv2]; decide
      · rw [hval_old l hl hdv]
        constructor
        · intro hnz
          rcases (htr.2.2.2.2.1 l hl).mp hnz with ⟨i, hi, hi_eq⟩
          exact ⟨i, Nat.lt_succ_of_lt hi, by rw [htrl_old i hi]; exact hi_eq⟩
        · rintro ⟨i, hi, hi_eq⟩
          by_cases hlt : i < te
          · rw [htrl_old i hlt] at hi_eq
            exact (htr.2.2.2.2.1 l hl).mpr ⟨i, hlt, hi_eq⟩
          · rw [n_eq_of_lt_succ hi hlt, htr_w] at hi_eq; exact absurd hi_eq.symm hdv
    · by_cases hlt : i < te
      · rw [htrl_old i hlt]
        have hi0 := htr.2.2.2.2.2.1 i hlt
        have hli : (scr[4224 + 5 * mv + i]?.getD 0#32).toNat < 2 * nv := hi0.1
        have hne := htrl_ne_v i hlt
        rw [hval_old _ hli hne, hval_old _ (fa1_nat_xor1_lt hli)
          (by rw [fa1_nat_xor1_div2]; exact hne), (hvar_old _ (n_div2_lt hli) hne).1]
        exact hi0
      · rw [n_eq_of_lt_succ hi hlt, htr_w, hv1, hv2, hlv]
        exact ⟨hlit_lt, rfl, rfl, Nat.le_refl _, hlvl_le_te1⟩
    · by_cases hjlt : j < te
      · rw [htrl_old i (Nat.lt_trans hij hjlt), htrl_old j hjlt]
        have hli : (scr[4224 + 5 * mv + i]?.getD 0#32).toNat < 2 * nv :=
          (htr.2.2.2.2.2.1 i (Nat.lt_trans hij hjlt)).1
        have hlj : (scr[4224 + 5 * mv + j]?.getD 0#32).toNat < 2 * nv :=
          (htr.2.2.2.2.2.1 j hjlt).1
        rw [(hvar_old _ (n_div2_lt hli) (htrl_ne_v i (Nat.lt_trans hij hjlt))).1,
          (hvar_old _ (n_div2_lt hlj) (htrl_ne_v j hjlt)).1]
        exact htr.2.2.2.2.2.2.1 i j hij hjlt
      · have heq : j = te := n_eq_of_lt_succ hj hjlt; subst heq
        rw [htrl_old i hij, htr_w, hlv]
        have hli : (scr[4224 + 5 * mv + i]?.getD 0#32).toNat < 2 * nv :=
          (htr.2.2.2.2.2.1 i hij).1
        rw [(hvar_old _ (n_div2_lt hli) (htrl_ne_v i hij)).1]
        exact ⟨htrl_ne_v i hij, (htr.2.2.2.2.2.1 i hij).2.2.2.1⟩
    · intro h0
      by_cases hveq : v = lit.toNat / 2
      · subst hveq
        rcases n_eq_or_xor1 (n_mul2_div2 (lit.toNat / 2)) with h | h
        · rw [h, hv1] at h0; cases h0
        · rw [h, hv2] at h0; cases h0
      · rw [hval_old (2 * v) (n_mul2_lt hv) ((n_mul2_div2 v).symm ▸ hveq)] at h0
        rw [(hvar_old v hv hveq).1, (hvar_old v hv hveq).2]
        exact htr.2.2.2.2.2.2.2.1 v hv h0
    · by_cases hilt : i < te
      · rw [htrl_old i hilt, htrl_old j (Nat.lt_trans hji hilt)]
        have hli : (scr[4224 + 5 * mv + i]?.getD 0#32).toNat < 2 * nv :=
          (htr.2.2.2.2.2.1 i hilt).1
        have hlj : (scr[4224 + 5 * mv + j]?.getD 0#32).toNat < 2 * nv :=
          (htr.2.2.2.2.2.1 j (Nat.lt_trans hji hilt)).1
        rw [(hvar_old _ (n_div2_lt hli) (htrl_ne_v i hilt)).1,
          (hvar_old _ (n_div2_lt hlj) (htrl_ne_v j (Nat.lt_trans hji hilt))).1,
          (hvar_old _ (n_div2_lt hli) (htrl_ne_v i hilt)).2]
        exact htr.2.2.2.2.2.2.2.2.1 i j hji hilt
      · have heq : i = te := n_eq_of_lt_succ hi hilt; subst heq
        rw [htr_w, htrl_old j hji, hlv, hrs, Option.getD_some]
        have hlj : (scr[4224 + 5 * mv + j]?.getD 0#32).toNat < 2 * nv :=
          (htr.2.2.2.2.2.1 j hji).1
        rw [(hvar_old _ (n_div2_lt hlj) (htrl_ne_v j hji)).1]
        intro _ hlv_eq
        rcases hrsn_c with ⟨_, _, hall_lt⟩ | ⟨hne_r, _⟩
        · have := hall_lt j hji; rw [hlv_eq] at this; exact absurd this (Nat.lt_irrefl _)
        · exact hne_r
    · by_cases hilt : i < te
      · rw [htrl_old i hilt]
        have hli : (scr[4224 + 5 * mv + i]?.getD 0#32).toNat < 2 * nv :=
          (htr.2.2.2.2.2.1 i hilt).1
        rw [(hvar_old _ (n_div2_lt hli) (htrl_ne_v i hilt)).1,
          (hvar_old _ (n_div2_lt hli) (htrl_ne_v i hilt)).2]
        rcases htr.2.2.2.2.2.2.2.2.2.1 i hilt with hdec | ⟨hrlt, hmem, hoth⟩
        · exact Or.inl hdec
        · right
          refine ⟨hrlt, ?_, ?_⟩
          · rcases hmem with ⟨k, hk, hlk⟩
            exact ⟨k, by rw [hsz_eq _ hrlt]; exact hk, by rw [hlit_eq _ hrlt k hk]; exact hlk⟩
          · intro k hk hne'
            rw [hsz_eq _ hrlt] at hk
            rw [hlit_eq _ hrlt k hk] at hne' ⊢
            rcases hoth k hk hne' with ⟨j, hji, hj⟩
            exact ⟨j, hji, by rw [htrl_old j (Nat.lt_trans hji hilt)]; exact hj⟩
      · have heq : i = te := n_eq_of_lt_succ hi hilt; subst heq
        rw [htr_w, hlv, hrs, Option.getD_some]
        rcases hrsn_c with ⟨hinv, hpos, _⟩ | ⟨_, hrlt, hmem, hoth⟩
        · exact Or.inl ⟨hinv, hpos⟩
        · right
          refine ⟨hrlt, ?_, ?_⟩
          · rcases hmem with ⟨k, hk, hlk⟩
            exact ⟨k, by rw [hsz_eq _ hrlt]; exact hk, by rw [hlit_eq _ hrlt k hk]; exact hlk⟩
          · intro k hk hne'
            rw [hsz_eq _ hrlt] at hk
            rw [hlit_eq _ hrlt k hk] at hne' ⊢
            rcases hoth k hk hne' with ⟨j, hj, hj_eq⟩
            exact ⟨j, hj, by rw [htrl_old j hj]; exact hj_eq⟩
    · have ⟨hielt, hiall⟩ := htr.2.2.2.2.2.2.2.2.2.2 hne
      refine ⟨hielt, fun k hk => ?_⟩
      rw [hsz_eq _ hielt] at hk
      rw [hlit_eq _ hielt k hk]
      rcases hiall k hk with ⟨i, hi, hti, hl0⟩
      have hli : (scr[4224 + 5 * mv + i]?.getD 0#32).toNat < 2 * nv := (htr.2.2.2.2.2.1 i hi).1
      have hdv : dk6Lit scr (scr[fkhIncons]?.getD 0xFFFFFFFF#32).toNat k / 2 =
          (scr[4224 + 5 * mv + i]?.getD 0#32).toNat / 2 := by rw [hti, fa1_nat_xor1_div2]
      refine ⟨i, Nat.lt_succ_of_lt hi, by rw [htrl_old i hi]; exact hti, ?_⟩
      rw [hdv, (hvar_old _ (n_div2_lt hli) (htrl_ne_v i hi)).1, ← hdv]; exact hl0
  exact ⟨hbuf', hcl', hu', hw', htr', hfl'⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition
