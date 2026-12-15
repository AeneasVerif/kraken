/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Spec.Definition
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.FcHelpers

/-!
# Helpers for `kissat_def_kitten_shrink_and_shuffle` (`Proofs.Definition.FcShrinkHelpers`)

Pure invariant predicates, `FidK6BufOk` preservation lemmas, `BitVec` address lemmas, and
sub-invariant step lemmas for `kissat_def_kitten_shrink_and_shuffle`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 0. Pure `Nat` & Scratch-Region Micro-Kit -/

private theorem n_lt_of_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem n_div2_lt {l n : Nat} (h : l < 2 * n) : l / 2 < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm 2 n ▸ h)
private theorem n_mul_lt_mul {c a b x : Nat} (hx : x < c * a) (hab : a ≤ b) : x < c * b :=
  Nat.lt_of_lt_of_le hx (Nat.mul_le_mul_left c hab)
private theorem n_2lt8 {w nc mv : Nat} (hw : w < 2 * nc) (hnc : nc ≤ 4 * mv) : w < 8 * mv := by
  have h1 := Nat.lt_of_lt_of_le hw (Nat.mul_le_mul_left 2 hnc)
  rwa [← Nat.mul_assoc] at h1
private theorem n_2k_lt_2succ (n : Nat) : 2 * n < 2 * (n + 1) :=
  Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self n) (by decide)
private theorem n_2k1_lt_2succ (n : Nat) : 2 * n + 1 < 2 * (n + 1) := by
  rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_lt_add_left (by decide) _
private theorem k_mul1 {a b : Nat} (h : a < b) : a < 1 * b := (Nat.one_mul b).symm ▸ h
private theorem k_ge4224 {a b : Nat} : 4224 ≤ 4224 + a + b :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
private theorem k_hdr_lt_reg {i a b : Nat} (hi : i < 4224) : i < 4224 + a + b :=
  Nat.lt_of_lt_of_le hi k_ge4224
private theorem k_hdr_lt_base {i a : Nat} (hi : i < 4224) : i < 4224 + a :=
  Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
private theorem k_hdr_ne_reg {i a b : Nat} (hi : i < 4224) : i ≠ 4224 + a + b :=
  Nat.ne_of_lt (k_hdr_lt_reg hi)
private theorem k_reg_lt_base (k1 c1 k2 : Nat) {mv x : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x < 4224 + k2 * mv := by
  have h1 : (k1 + c1) * mv ≤ k2 * mv := Nat.mul_le_mul_right mv (of_decide_eq_true hk)
  rw [Nat.add_mul] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _)
    (Nat.add_assoc 4224 (k1 * mv) (c1 * mv) ▸ Nat.add_le_add_left h1 4224)
private theorem k_reg_lt_reg (k1 c1 k2 : Nat) {mv x y : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x < 4224 + k2 * mv + y :=
  Nat.lt_of_lt_of_le (k_reg_lt_base k1 c1 k2 hx hk) (Nat.le_add_right _ _)
private theorem k_base_le (k1 k2 : Nat) {mv : Nat} (hk : decide (k1 ≤ k2) = true) :
    4224 + k1 * mv ≤ 4224 + k2 * mv :=
  Nat.add_le_add_left (Nat.mul_le_mul_right mv (of_decide_eq_true hk)) 4224
private theorem k_reg_ge_base (k1 k2 : Nat) {mv x : Nat} (hk : decide (k1 ≤ k2) = true) :
    4224 + k1 * mv ≤ 4224 + k2 * mv + x :=
  Nat.le_trans (k_base_le k1 k2 hk) (Nat.le_add_right _ _)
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
private theorem k_reg0_lt_base (k2 : Nat) {mv x : Nat} (hx : x < mv)
    (hk : decide (1 ≤ k2) = true) : 4224 + x < 4224 + k2 * mv := by
  have h1 := k_reg_lt_base 0 1 k2 (k_mul1 hx) hk; rwa [Nat.zero_mul, Nat.add_zero] at h1
private theorem k_reg1_lt_base (k2 : Nat) {mv x : Nat} (hx : x < mv)
    (hk : decide (2 ≤ k2) = true) : 4224 + mv + x < 4224 + k2 * mv := by
  have h1 := k_reg_lt_base 1 1 k2 (k_mul1 hx) hk; rwa [Nat.one_mul] at h1
private theorem k_reg_same_ne {a x y : Nat} (h : x ≠ y) : a + x ≠ a + y :=
  fun heq => h (Nat.add_left_cancel heq)
private theorem dk6_off_add_lt_of_end {scr : List (BitVec 32)} {cid off k : Nat}
    (hend : dk6End scr cid ≤ off) (hk : k < dk6Sz scr cid) : dk6Off scr cid + k < off := by
  unfold dk6End at hend; split at hend
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.le_trans (Nat.le_add_right _ _) hend)
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hend
private theorem dk6_wmem_flatten {chs : List (List Nat)} {l w : Nat}
    (hl : l < chs.length) (hw : w ∈ chs[l]?.getD []) : w ∈ chs.flatten :=
  List.mem_flatten.mpr
    ⟨chs[l]?.getD [], by rw [List.getElem?_eq_getElem hl]; exact List.getElem_mem _, hw⟩
private theorem finish_set4_props {scr : List (BitVec 32)} {new_nc_v dst_v nu_v : BitVec 32}
    (hmin : 4224 ≤ scr.length) :
    let sf := (((scr.set 4193 new_nc_v).set 4194 new_nc_v).set 4206 dst_v).set 4211 nu_v
    sf.length = scr.length ∧
    (∀ j, j ≠ 4193 → j ≠ 4194 → j ≠ 4206 → j ≠ 4211 → sf[j]? = scr[j]?) ∧
    (∀ j, 4224 ≤ j → sf[j]? = scr[j]?) ∧
    sf[fkhNc]? = some new_nc_v ∧ sf[fkhOrigNc]? = some new_nc_v ∧
    sf[fkhAlen]? = some dst_v ∧ sf[fkhNunits]? = some nu_v := by
  intro sf
  have hne : ∀ j, j ≠ 4193 → j ≠ 4194 → j ≠ 4206 → j ≠ 4211 → sf[j]? = scr[j]? :=
    fun _ h1 h2 h3 h4 => by
      dsimp only [sf]
      rw [List.getElem?_set_ne h4.symm, List.getElem?_set_ne h3.symm,
        List.getElem?_set_ne h2.symm, List.getElem?_set_ne h1.symm]
  have hge : ∀ j, 4224 ≤ j → sf[j]? = scr[j]? := fun _ hj =>
    hne _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hj))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hj))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hj))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hj))
  refine ⟨by dsimp only [sf]; simp only [List.length_set], hne, hge, ?_, ?_, ?_, ?_⟩
  · dsimp only [sf]; unfold fkhNc
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_ne (by decide),
      List.getElem?_set_self (Nat.lt_of_lt_of_le (by decide) hmin)]
  · dsimp only [sf]; unfold fkhOrigNc
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_set_self (by rw [List.length_set]; exact Nat.lt_of_lt_of_le (by decide) hmin)]
  · dsimp only [sf]; unfold fkhAlen
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_self
      (by simp only [List.length_set]; exact Nat.lt_of_lt_of_le (by decide) hmin)]
  · dsimp only [sf]; unfold fkhNunits
    exact List.getElem?_set_self
      (by simp only [List.length_set]; exact Nat.lt_of_lt_of_le (by decide) hmin)

/-! ## 1. Arithmetic & Index Helpers -/

public theorem shrink_off_add (mv x : BitVec 32) {k : Nat}
    (hmv : mv.toNat ≤ 8192) (hk : k ≤ 47) (hx : x.toNat < 2 ^ 20) :
    (4224#32 + BitVec.ofNat 32 k * mv + x).toNat = 4224 + k * mv.toNat + x.toNat :=
  fa1_k6_off_add mv x hmv hk (Nat.lt_trans hx (by decide))

public theorem shrink_shl2_toNat {x : BitVec 32} (hx : x.toNat < 2 ^ 29) :
    (x <<< 2#32).toNat = 4 * x.toNat :=
  fa1_bv32_shl2 (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx (by decide)) (by decide))

private theorem shrink_and_16_id {x : BitVec 32} (hx : x.toNat < 65536) :
    (x &&& 65535#32).toNat = x.toNat := by
  rw [BitVec.toNat_and, show (65535#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

private theorem shrink_and_core_zero_of_lt {x : BitVec 32} (hx : x.toNat < 65536) :
    (x &&& 1073741824#32) = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0#32 : BitVec 32).toNat = 0 from rfl,
    show (1073741824#32 : BitVec 32).toNat = 2 ^ 30 from rfl]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases hk : 30 = k
  · subst hk; simp [Nat.testBit_lt_two_pow (Nat.lt_trans hx (by decide) : x.toNat < 2 ^ 30)]
  · simp [hk]

/-! ## 2. Base Footprint & Compaction Invariants -/

/-- Footprint invariant maintained through all phases of `kissat_def_kitten_shrink_and_shuffle`:
preserves array length, `[0 .. m8PosMask)`, `[4132 .. fkhGenLo)`, `fkhMaxV`, and `fkhAcap`. -/
@[expose] public def ShrinkInv (scr0 scr : List (BitVec 32)) (mv acap : BitVec 32) : Prop :=
  scr.length = scr0.length ∧
  (∀ i < m8PosMask, scr[i]? = scr0[i]?) ∧
  (∀ i, 4132 ≤ i → i < fkhGenLo → scr[i]? = scr0[i]?) ∧
  scr[fkhMaxV]? = some mv ∧
  scr[fkhAcap]? = some acap

public theorem shrinkInv_init {scr0 : List (BitVec 32)} {mv acap : BitVec 32}
    (_hok : FidK6BufOk scr0) (hmv : scr0[fkhMaxV]? = some mv) (hac : scr0[fkhAcap]? = some acap) :
    ShrinkInv scr0 scr0 mv acap :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl, hmv, hac⟩

public theorem shrinkInv_set {scr0 scr : List (BitVec 32)} {mv acap v : BitVec 32} {idx : Nat}
    (h : ShrinkInv scr0 scr mv acap) (_hlen : idx < scr.length)
    (hloc : (m8PosMask ≤ idx ∧ idx < 4132) ∨ (fkhGenLo ≤ idx ∧ idx ≠ fkhMaxV ∧ idx ≠ fkhAcap)) :
    ShrinkInv scr0 (scr.set idx v) mv acap := by
  refine ⟨by rw [List.length_set, h.1], fun i hi => ?_, fun i h1 h2 => ?_, ?_, ?_⟩
  · rw [List.getElem?_set_ne (Nat.ne_of_gt ?_)]; exact h.2.1 i hi
    rcases hloc with ⟨hlo, _⟩ | ⟨hlo, _, _⟩
    · exact Nat.lt_of_lt_of_le hi hlo
    · exact Nat.lt_of_lt_of_le hi (Nat.le_trans (by decide) hlo)
  · rw [List.getElem?_set_ne ?_]; exact h.2.2.1 i h1 h2
    rcases hloc with ⟨_, hhi⟩ | ⟨hlo, _, _⟩
    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hhi h1)
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h2 hlo)
  · rw [List.getElem?_set_ne ?_]; exact h.2.2.2.1
    rcases hloc with ⟨_, hhi⟩ | ⟨_, hne, _⟩
    · exact Nat.ne_of_lt (Nat.lt_trans hhi (by decide))
    · exact hne
  · rw [List.getElem?_set_ne ?_]; exact h.2.2.2.2
    rcases hloc with ⟨_, hhi⟩ | ⟨_, _, hne⟩
    · exact Nat.ne_of_lt (Nat.lt_trans hhi (by decide))
    · exact hne

public theorem shrinkInv_k_ge {scr0 scr : List (BitVec 32)} {mv acap v : BitVec 32} {idx : Nat}
    (h : ShrinkInv scr0 scr mv acap) (hlen : idx < scr.length) (hge : 4224 ≤ idx) :
    ShrinkInv scr0 (scr.set idx v) mv acap :=
  shrinkInv_set h hlen (Or.inr ⟨Nat.le_trans (by decide) hge,
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hge),
    Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hge)⟩)

public theorem shrinkInv_of_watch {scr0 scr scr' : List (BitVec 32)} {mv acap : BitVec 32}
    (h : ShrinkInv scr0 scr mv acap) (hlen' : scr'.length = scr.length)
    (hpres : ∀ idx < scr.length, (idx < 4224 + 11 * mv.toNat ∨
      (4224 + 29 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
      4224 + 47 * mv.toNat ≤ idx) → scr'[idx]? = scr[idx]?)
    (hfit : 4215 ≤ scr0.length) :
    ShrinkInv scr0 scr' mv acap := by
  have hfit' : 4215 ≤ scr.length := h.1.symm ▸ hfit
  have hlo : ∀ i < 4215, scr'[i]? = scr[i]? := fun i hi =>
    hpres i (Nat.lt_of_lt_of_le hi hfit') (Or.inl (k_hdr_lt_base (Nat.lt_trans hi (by decide))))
  refine ⟨hlen'.trans h.1,
    fun i hi => (hlo i (Nat.lt_trans hi (by decide))).trans (h.2.1 i hi),
    fun i h1 h2 => (hlo i (Nat.lt_trans h2 (by decide))).trans (h.2.2.1 i h1 h2),
    (hlo fkhMaxV (by decide)).trans h.2.2.2.1,
    (hlo fkhAcap (by decide)).trans h.2.2.2.2⟩

public theorem shrinkInv_of_pickRandom {scr0 scr scr' : List (BitVec 32)} {mv acap : BitVec 32}
    (h : ShrinkInv scr0 scr mv acap) (hlen' : scr'.length = scr.length)
    (hpres : ∀ idx < scr.length, (idx < fkhGenLo ∨ fkhGenHi < idx) → scr'[idx]? = scr[idx]?)
    (hfit : 4215 ≤ scr0.length) :
    ShrinkInv scr0 scr' mv acap := by
  have hfit' : 4215 ≤ scr.length := h.1.symm ▸ hfit
  refine ⟨hlen'.trans h.1,
    fun i hi => (hpres i (Nat.lt_of_lt_of_le (Nat.lt_trans hi (by decide)) hfit')
      (Or.inl (Nat.lt_trans hi (by decide)))).trans (h.2.1 i hi),
    fun i h1 h2 => (hpres i (Nat.lt_of_lt_of_le (Nat.lt_trans h2 (by decide)) hfit')
      (Or.inl h2)).trans (h.2.2.1 i h1 h2),
    (hpres fkhMaxV (Nat.lt_of_lt_of_le (by decide) hfit') (Or.inr (by decide))).trans h.2.2.2.1,
    (hpres fkhAcap (Nat.lt_of_lt_of_le (by decide) hfit') (Or.inr (by decide))).trans h.2.2.2.2⟩

/-! ## 3. `FidK6BufOk` Preservation Through Compaction & Shuffles -/

/-- Clause metadata invariant during compaction loop (`cid < onc`):
every compacted slot `k < new_nc` fits in `[0, dst_off)` with `(meta &&& 1073741824) = 0`,
and every slot `k ∈ [new_nc, 4 * mv)` still matches the pre-compaction metadata `scr_pre`. -/
@[expose] public def CompactClOk (scr_pre scr : List (BitVec 32)) (mv acap : BitVec 32)
    (new_nc dst_off : Nat) : Prop :=
  new_nc ≤ 4 * mv.toNat ∧ dst_off ≤ acap.toNat ∧
  scr[fkhMaxV]? = some mv ∧ scr[fkhNc]? = scr_pre[fkhNc]? ∧
  scr[fkhAlen]? = scr_pre[fkhAlen]? ∧ scr[fkhAcap]? = some acap ∧
  (∀ k < new_nc,
    (scr[4224 + 29 * mv.toNat + k]?.getD 0#32).toNat +
      ((scr[4224 + 33 * mv.toNat + k]?.getD 0#32) &&& 65535#32).toNat ≤ dst_off ∧
    (scr[4224 + 33 * mv.toNat + k]?.getD 0#32 &&& 1073741824#32) = 0#32) ∧
  (∀ k, new_nc ≤ k → k < 4 * mv.toNat →
    scr[4224 + 29 * mv.toNat + k]? = scr_pre[4224 + 29 * mv.toNat + k]? ∧
    scr[4224 + 33 * mv.toNat + k]? = scr_pre[4224 + 33 * mv.toNat + k]? ∧
    scr[4224 + 37 * mv.toNat + k]? = scr_pre[4224 + 37 * mv.toNat + k]?)

private theorem compactClOk_of_pres {scr_pre scr scr' : List (BitVec 32)} {mv acap : BitVec 32}
    {new_nc dst_off : Nat} (hcl : CompactClOk scr_pre scr mv acap new_nc dst_off)
    (hmv : scr'[fkhMaxV]? = scr[fkhMaxV]?) (hnc : scr'[fkhNc]? = scr[fkhNc]?)
    (hal : scr'[fkhAlen]? = scr[fkhAlen]?) (hac : scr'[fkhAcap]? = scr[fkhAcap]?)
    (hcl_eq : ∀ k < 4 * mv.toNat,
      scr'[4224 + 29 * mv.toNat + k]? = scr[4224 + 29 * mv.toNat + k]? ∧
      scr'[4224 + 33 * mv.toNat + k]? = scr[4224 + 33 * mv.toNat + k]? ∧
      scr'[4224 + 37 * mv.toNat + k]? = scr[4224 + 37 * mv.toNat + k]?) :
    CompactClOk scr_pre scr' mv acap new_nc dst_off :=
  ⟨hcl.1, hcl.2.1, hmv.trans hcl.2.2.1, hnc.trans hcl.2.2.2.1,
    hal.trans hcl.2.2.2.2.1, hac.trans hcl.2.2.2.2.2.1,
    fun k hk => by
      have h := hcl_eq k (Nat.lt_of_lt_of_le hk hcl.1)
      rw [h.1, h.2.1]; exact hcl.2.2.2.2.2.2.1 k hk,
    fun k hk1 hk2 => by
      have h := hcl_eq k hk2
      rw [h.1, h.2.1, h.2.2]; exact hcl.2.2.2.2.2.2.2 k hk1 hk2⟩

public theorem compactClOk_init {scr_pre : List (BitVec 32)} {mv acap : BitVec 32}
    (_hok : FidK6BufOk scr_pre) (hmv : scr_pre[fkhMaxV]? = some mv)
    (hac : scr_pre[fkhAcap]? = some acap) :
    CompactClOk scr_pre scr_pre mv acap 0 0 :=
  ⟨Nat.zero_le _, Nat.zero_le _, hmv, rfl, rfl, hac,
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

private theorem compactClOk_set_ge41 {scr_pre scr : List (BitVec 32)} {mv acap v : BitVec 32}
    {new_nc dst_off idx : Nat}
    (hcl : CompactClOk scr_pre scr mv acap new_nc dst_off)
    (hidx : 4224 + 41 * mv.toNat ≤ idx) :
    CompactClOk scr_pre (scr.set idx v) mv acap new_nc dst_off := by
  have hlt : ∀ {j}, j < 4224 + 41 * mv.toNat → (scr.set idx v)[j]? = scr[j]? := fun {j} hj =>
    List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hj hidx))
  exact compactClOk_of_pres hcl (hlt (k_hdr_lt_base (by decide))) (hlt (k_hdr_lt_base (by decide)))
    (hlt (k_hdr_lt_base (by decide))) (hlt (k_hdr_lt_base (by decide)))
    fun k hk => ⟨hlt (k_reg_lt_base 29 4 41 hk rfl), hlt (k_reg_lt_base 33 4 41 hk rfl),
      hlt (k_reg_lt_base 37 4 41 hk rfl)⟩

public theorem compactClOk_set_arena {scr_pre scr : List (BitVec 32)} {mv acap v : BitVec 32}
    {new_nc dst_off idx : Nat}
    (hcl : CompactClOk scr_pre scr mv acap new_nc dst_off)
    (hidx : 4224 + 47 * mv.toNat ≤ idx) :
    CompactClOk scr_pre (scr.set idx v) mv acap new_nc dst_off :=
  compactClOk_set_ge41 hcl (Nat.le_trans (k_base_le 41 47 rfl) hidx)

public theorem compactClOk_set_4199 {scr_pre scr : List (BitVec 32)} {mv acap v : BitVec 32}
    {new_nc dst_off : Nat}
    (hcl : CompactClOk scr_pre scr mv acap new_nc dst_off) :
    CompactClOk scr_pre (scr.set 4199 v) mv acap new_nc dst_off :=
  compactClOk_of_pres hcl (List.getElem?_set_ne (by decide)) (List.getElem?_set_ne (by decide))
    (List.getElem?_set_ne (by decide)) (List.getElem?_set_ne (by decide))
    fun _ _ => ⟨List.getElem?_set_ne (k_hdr_ne_reg (by decide)),
      List.getElem?_set_ne (k_hdr_ne_reg (by decide)),
      List.getElem?_set_ne (k_hdr_ne_reg (by decide))⟩

public theorem compactClOk_set_units {scr_pre scr : List (BitVec 32)} {mv acap v : BitVec 32}
    {new_nc dst_off idx : Nat}
    (hcl : CompactClOk scr_pre scr mv acap new_nc dst_off)
    (hidx : 4224 + 41 * mv.toNat ≤ idx) :
    CompactClOk scr_pre (scr.set idx v) mv acap new_nc dst_off :=
  compactClOk_set_ge41 hcl hidx

public theorem compactClOk_of_watch {scr_pre scr scr' : List (BitVec 32)} {mv acap : BitVec 32}
    {new_nc dst_off : Nat}
    (hcl : CompactClOk scr_pre scr mv acap new_nc dst_off)
    (_hlen' : scr'.length = scr.length) (hfit : 4224 + 47 * mv.toNat ≤ scr.length)
    (hpres : ∀ idx < scr.length, (idx < 4224 + 11 * mv.toNat ∨
      (4224 + 29 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
      4224 + 47 * mv.toNat ≤ idx) → scr'[idx]? = scr[idx]?) :
    CompactClOk scr_pre scr' mv acap new_nc dst_off := by
  have hhdr : ∀ j, decide (j < 4224) = true → scr'[j]? = scr[j]? := fun j hj =>
    hpres j (Nat.lt_of_lt_of_le (of_decide_eq_true hj) (Nat.le_trans (Nat.le_add_right _ _) hfit))
      (Or.inl (k_hdr_lt_base (of_decide_eq_true hj)))
  have hcl_r : ∀ k c, decide (29 ≤ k) = true → decide (k + 4 ≤ 45) = true →
      c < 4 * mv.toNat → scr'[4224 + k * mv.toNat + c]? = scr[4224 + k * mv.toNat + c]? :=
    fun k c hlo hhi hc =>
      have hlt45 := k_reg_lt_base k 4 45 hc hhi
      hpres _ (Nat.lt_of_lt_of_le hlt45 (Nat.le_trans (k_base_le 45 47 rfl) hfit))
        (Or.inr (Or.inl ⟨k_reg_ge_base 29 k hlo, hlt45⟩))
  exact compactClOk_of_pres hcl (hhdr fkhMaxV rfl) (hhdr fkhNc rfl) (hhdr fkhAlen rfl)
    (hhdr fkhAcap rfl) fun c hc => ⟨hcl_r 29 c rfl rfl hc, hcl_r 33 c rfl rfl hc,
      hcl_r 37 c rfl rfl hc⟩

public theorem compactClOk_step {scr_pre scr : List (BitVec 32)} {mv acap dst_v sz aux : BitVec 32}
    {new_nc dst_off : Nat}
    (hcl : CompactClOk scr_pre scr mv acap new_nc dst_off)
    (_hmv_lo : 256 ≤ mv.toNat) (hlen : 4224 + 47 * mv.toNat + acap.toNat ≤ scr.length)
    (hnc_lt : new_nc < 4 * mv.toNat) (hdst_eq : dst_v.toNat = dst_off)
    (hsz_lt : sz.toNat < 65536) (hfit : dst_off + sz.toNat ≤ acap.toNat) :
    let scr1 := scr.set (4224 + 29 * mv.toNat + new_nc) dst_v
    let scr2 := scr1.set (4224 + 33 * mv.toNat + new_nc) sz
    let scr3 := scr2.set (4224 + 37 * mv.toNat + new_nc) aux
    CompactClOk scr_pre scr3 mv acap (new_nc + 1) (dst_off + sz.toNat) := by
  intro scr1 scr2 scr3
  have hlen1 : scr1.length = scr.length := List.length_set
  have hne3 : ∀ j, j ≠ 4224 + 29 * mv.toNat + new_nc → j ≠ 4224 + 33 * mv.toNat + new_nc →
      j ≠ 4224 + 37 * mv.toNat + new_nc → scr3[j]? = scr[j]? := fun _ h1 h2 h3 => by
    dsimp only [scr3, scr2, scr1]
    rw [List.getElem?_set_ne h3.symm, List.getElem?_set_ne h2.symm, List.getElem?_set_ne h1.symm]
  have hhdr : ∀ j, decide (j < 4224) = true → scr3[j]? = scr[j]? := fun _ hj =>
    hne3 _ (k_hdr_ne_reg (of_decide_eq_true hj)) (k_hdr_ne_reg (of_decide_eq_true hj))
      (k_hdr_ne_reg (of_decide_eq_true hj))
  refine ⟨hnc_lt, hfit, (hhdr fkhMaxV rfl).trans hcl.2.2.1, (hhdr fkhNc rfl).trans hcl.2.2.2.1,
    (hhdr fkhAlen rfl).trans hcl.2.2.2.2.1, (hhdr fkhAcap rfl).trans hcl.2.2.2.2.2.1,
    fun k hk => ?_, fun k hk1 hk2 => ?_⟩
  · by_cases hk_eq : k = new_nc
    · subst hk_eq
      dsimp only [scr3, scr2, scr1]
      rw [List.getElem?_set_ne (k_reg_ne_hi 29 4 37 hnc_lt rfl),
        List.getElem?_set_ne (k_reg_ne_hi 29 4 33 hnc_lt rfl),
        List.getElem?_set_self (k_reg_lt_len 29 4 hnc_lt hlen rfl),
        List.getElem?_set_ne (k_reg_ne_hi 33 4 37 hnc_lt rfl),
        List.getElem?_set_self (hlen1.symm ▸ k_reg_lt_len 33 4 hnc_lt hlen rfl),
        Option.getD_some, Option.getD_some, hdst_eq, shrink_and_16_id hsz_lt,
        shrink_and_core_zero_of_lt hsz_lt]
      exact ⟨Nat.le_refl _, rfl⟩
    · have hk_lt : k < new_nc := n_lt_of_lt_succ_ne hk hk_eq
      have hk4 : k < 4 * mv.toNat := Nat.lt_trans hk_lt hnc_lt
      rw [hne3 _ (k_reg_same_ne hk_eq) (k_reg_ne_lo 29 4 33 hk4 rfl) (k_reg_ne_lo 29 4 37 hk4 rfl),
        hne3 _ (k_reg_ne_hi 29 4 33 hnc_lt rfl) (k_reg_same_ne hk_eq) (k_reg_ne_lo 33 4 37 hk4 rfl)]
      have h0 := hcl.2.2.2.2.2.2.1 k hk_lt
      exact ⟨Nat.le_trans h0.1 (Nat.le_add_right _ _), h0.2⟩
  · have hne_k : k ≠ new_nc := Nat.ne_of_gt hk1
    have h0 := hcl.2.2.2.2.2.2.2 k (Nat.le_of_succ_le hk1) hk2
    rw [hne3 _ (k_reg_same_ne hne_k) (k_reg_ne_lo 29 4 33 hk2 rfl) (k_reg_ne_lo 29 4 37 hk2 rfl),
      hne3 _ (k_reg_ne_hi 29 4 33 hnc_lt rfl) (k_reg_same_ne hne_k) (k_reg_ne_lo 33 4 37 hk2 rfl),
      hne3 _ (k_reg_ne_hi 29 4 37 hnc_lt rfl) (k_reg_ne_hi 33 4 37 hnc_lt rfl)
        (k_reg_same_ne hne_k)]
    exact h0

public theorem shrink_bufOk_of_compact {scr_pre scr : List (BitVec 32)} {mv acap : BitVec 32}
    {new_nc dst_off : Nat}
    (hok_pre : FidK6BufOk scr_pre) (hmv_pre : scr_pre[fkhMaxV]? = some mv)
    (hac_pre : scr_pre[fkhAcap]? = some acap)
    (hcl : CompactClOk scr_pre scr mv acap new_nc dst_off)
    (hlen : scr.length = scr_pre.length) :
    FidK6BufOk scr := by
  have hfit_pre := fidK6BufOk_fit hok_pre
  have hnc_pre := fidK6BufOk_nc_le hok_pre
  have halen_pre := fidK6BufOk_alen_le hok_pre
  rw [hmv_pre, Option.getD_some] at hfit_pre hnc_pre
  rw [hac_pre, Option.getD_some] at hfit_pre halen_pre
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun cid hcid => ?_⟩
  · rw [hcl.2.2.1]; simpa [hmv_pre] using hok_pre.1
  · rw [hcl.2.2.1]; simpa [hmv_pre] using hok_pre.2.1
  · rw [hcl.2.2.1, hcl.2.2.2.2.2.1, Option.getD_some, Option.getD_some, hlen]; exact hfit_pre
  · rw [hlen]; exact hok_pre.2.2.2.1
  · rw [hcl.2.2.1, Option.getD_some, hcl.2.2.2.1]; exact hnc_pre
  · rw [hcl.2.2.2.2.1, hcl.2.2.2.2.2.1, Option.getD_some]; exact halen_pre
  · rw [hcl.2.2.2.1] at hcid
    have hcid_4 : cid < 4 * mv.toNat := Nat.lt_of_lt_of_le hcid hnc_pre
    have hcl_pre := hok_pre.2.2.2.2.2.2 cid hcid
    rw [hmv_pre, hac_pre, Option.getD_some, Option.getD_some] at hcl_pre
    rw [hcl.2.2.1, hcl.2.2.2.2.2.1, Option.getD_some, Option.getD_some]
    by_cases hlt : cid < new_nc
    · have hc := hcl.2.2.2.2.2.2.1 cid hlt
      exact ⟨Nat.le_trans hc.1 hcl.2.1, fun hbad => absurd hc.2 hbad⟩
    · have heqs := hcl.2.2.2.2.2.2.2 cid (Nat.le_of_not_lt hlt) hcid_4
      rw [heqs.1, heqs.2.1, heqs.2.2]
      exact hcl_pre

public theorem shrink_bufOk_of_finish_compact {scr_pre scr : List (BitVec 32)}
    {mv acap new_nc_v dst_v nu_v : BitVec 32}
    (hok_pre : FidK6BufOk scr_pre) (hmv_pre : scr_pre[fkhMaxV]? = some mv)
    (hac_pre : scr_pre[fkhAcap]? = some acap)
    (hcl : CompactClOk scr_pre scr mv acap new_nc_v.toNat dst_v.toNat)
    (hlen : scr.length = scr_pre.length) :
    let scr1 := (((scr.set 4193 new_nc_v).set 4194 new_nc_v).set 4206 dst_v).set 4211 nu_v
    FidK6BufOk scr1 ∧
    scr1[fkhMaxV]? = some mv ∧ scr1[fkhAcap]? = some acap ∧
    scr1[fkhNc]? = some new_nc_v ∧ scr1[fkhOrigNc]? = some new_nc_v := by
  intro scr1
  have hfit_pre := fidK6BufOk_fit hok_pre
  rw [hmv_pre, hac_pre, Option.getD_some, Option.getD_some] at hfit_pre
  have hmin : 4224 ≤ scr.length := Nat.le_trans k_ge4224 (hlen.symm ▸ hfit_pre)
  obtain ⟨hlen1, hne4, hge4, hnc_get, honc_get, hal_get, _⟩ :=
    finish_set4_props (new_nc_v := new_nc_v) (dst_v := dst_v) (nu_v := nu_v) hmin
  have hmv_get : scr1[fkhMaxV]? = some mv :=
    (hne4 fkhMaxV (by decide) (by decide) (by decide) (by decide)).trans hcl.2.2.1
  have hac_get : scr1[fkhAcap]? = some acap :=
    (hne4 fkhAcap (by decide) (by decide) (by decide) (by decide)).trans hcl.2.2.2.2.2.1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, fun cid hcid => ?_⟩, hmv_get, hac_get, hnc_get, honc_get⟩
  · rw [hmv_get]; simpa [hmv_pre] using hok_pre.1
  · rw [hmv_get]; simpa [hmv_pre] using hok_pre.2.1
  · rw [hmv_get, hac_get, hlen1, hlen]; exact hfit_pre
  · rw [hlen1, hlen]; exact hok_pre.2.2.2.1
  · rw [hmv_get, hnc_get]; exact hcl.1
  · rw [hal_get, hac_get]; exact hcl.2.1
  · rw [hnc_get, Option.getD_some] at hcid
    have hc := hcl.2.2.2.2.2.2.1 cid hcid
    rw [hmv_get, hac_get, Option.getD_some, Option.getD_some,
      hge4 _ k_ge4224, hge4 _ k_ge4224]
    exact ⟨Nat.le_trans hc.1 hcl.2.1, fun hbad => absurd hc.2 hbad⟩

public theorem shrink_bufOk_set_outside {scr scr' : List (BitVec 32)} {mv v : BitVec 32}
    {idx : Nat}
    (hok : FidK6BufOk scr) (hmv : scr[fkhMaxV]? = some mv) (heq : scr' = scr.set idx v)
    (hidx : (4200 ≤ idx ∧ idx ≤ 4203) ∨ (4224 ≤ idx ∧ idx < 4224 + 29 * mv.toNat) ∨
      4224 + 41 * mv.toNat ≤ idx) :
    FidK6BufOk scr' ∧ scr'[fkhMaxV]? = some mv ∧ scr'[fkhAcap]? = scr[fkhAcap]? ∧
      scr'[fkhNc]? = scr[fkhNc]? ∧ scr'[fkhOrigNc]? = scr[fkhOrigNc]? := by
  subst heq
  have hne_hdr : ∀ j, decide (j < 4200 ∨ (4204 ≤ j ∧ j < 4224)) = true → idx ≠ j := fun j hj => by
    have hj24 : j < 4224 := by
      rcases of_decide_eq_true hj with hlt | ⟨_, hhi⟩
      · exact Nat.lt_trans hlt (by decide)
      · exact hhi
    rcases hidx with ⟨h1, h2⟩ | ⟨h1, _⟩ | h1
    · rcases of_decide_eq_true hj with hlt | ⟨hlo, _⟩
      · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt h1)
      · exact Nat.ne_of_lt (Nat.lt_of_le_of_lt h2 (Nat.lt_of_lt_of_le (by decide) hlo))
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hj24 h1)
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hj24 (Nat.le_trans (Nat.le_add_right _ _) h1))
  have hne_cl : ∀ {j}, 4224 + 29 * mv.toNat ≤ j → j < 4224 + 41 * mv.toNat → idx ≠ j :=
    fun {j} h1 h2 => by
      rcases hidx with ⟨_, hhi⟩ | ⟨_, hhi⟩ | hlo
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hhi (by decide))
          (Nat.le_trans (Nat.le_add_right _ _) h1))
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hhi h1)
      · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h2 hlo)
  have hnc_le := fidK6BufOk_nc_le hok
  rw [hmv, Option.getD_some] at hnc_le
  refine ⟨fidK6BufOk_of_pres hok List.length_set
    (List.getElem?_set_ne (hne_hdr fkhMaxV rfl)) (List.getElem?_set_ne (hne_hdr fkhNc rfl))
    (List.getElem?_set_ne (hne_hdr fkhAlen rfl)) (List.getElem?_set_ne (hne_hdr fkhAcap rfl))
    fun cid hcid => ?_,
    (List.getElem?_set_ne (hne_hdr fkhMaxV rfl)).trans hmv,
    List.getElem?_set_ne (hne_hdr fkhAcap rfl), List.getElem?_set_ne (hne_hdr fkhNc rfl),
    List.getElem?_set_ne (hne_hdr fkhOrigNc rfl)⟩
  have hcid4 : cid < 4 * mv.toNat := Nat.lt_of_lt_of_le hcid hnc_le
  rw [hmv, Option.getD_some]
  have h33 := List.getElem?_set_ne (l := scr) (a := v)
    (hne_cl (k_reg_ge_base 29 33 rfl) (k_reg_lt_base 33 4 41 hcid4 rfl))
  exact ⟨List.getElem?_set_ne (hne_cl (k_reg_ge_base 29 29 rfl) (k_reg_lt_base 29 4 41 hcid4 rfl)),
    by rw [h33], by rw [h33],
    List.getElem?_set_ne (hne_cl (k_reg_ge_base 29 37 rfl) (k_reg_lt_base 37 4 41 hcid4 rfl))⟩

public theorem shrink_bufOk_of_pickRandom {scr scr' : List (BitVec 32)} {mv : BitVec 32}
    (hok : FidK6BufOk scr) (hmv : scr[fkhMaxV]? = some mv)
    (hlen' : scr'.length = scr.length)
    (hpres : ∀ idx < scr.length, (idx < fkhGenLo ∨ fkhGenHi < idx) → scr'[idx]? = scr[idx]?) :
    FidK6BufOk scr' ∧ scr'[fkhMaxV]? = some mv ∧ scr'[fkhAcap]? = scr[fkhAcap]? ∧
      scr'[fkhNc]? = scr[fkhNc]? ∧ scr'[fkhOrigNc]? = scr[fkhOrigNc]? := by
  have hfit := fidK6BufOk_fit hok
  have hnc_le := fidK6BufOk_nc_le hok
  rw [hmv, Option.getD_some] at hfit hnc_le
  have hhdr : ∀ j, decide (fkhGenHi < j ∧ j < 4224) = true → scr'[j]? = scr[j]? := fun j hj =>
    have ⟨h1, h2⟩ := of_decide_eq_true hj
    hpres j (Nat.lt_of_lt_of_le h2 (Nat.le_trans k_ge4224 hfit)) (Or.inr h1)
  have hreg : ∀ k c, decide (k + 4 ≤ 47) = true → c < 4 * mv.toNat →
      scr'[4224 + k * mv.toNat + c]? = scr[4224 + k * mv.toNat + c]? := fun k c hk hc =>
    hpres _ (k_reg_lt_len k 4 hc hfit hk) (Or.inr (k_hdr_lt_reg (by decide)))
  refine ⟨fidK6BufOk_of_pres hok hlen'
    (hhdr fkhMaxV rfl) (hhdr fkhNc rfl) (hhdr fkhAlen rfl) (hhdr fkhAcap rfl) fun cid hcid => ?_,
    (hhdr fkhMaxV rfl).trans hmv, hhdr fkhAcap rfl, hhdr fkhNc rfl, hhdr fkhOrigNc rfl⟩
  have hcid4 : cid < 4 * mv.toNat := Nat.lt_of_lt_of_le hcid hnc_le
  rw [hmv, Option.getD_some]
  have h33 := hreg 33 cid rfl hcid4
  exact ⟨hreg 29 cid rfl hcid4, by rw [h33], by rw [h33], hreg 37 cid rfl hcid4⟩

/-! ## 4. Semantic Soundness Helpers (`DefK6Inv`, `DefK6OrigSubset`, `DefK6MaskCoversCore`) -/

/-- Transitivity of `DefK6OrigSubset` with `DefK6OrigPres`. -/
public theorem dk6_origSubset_of_origPres {s0 s1 s2 : List (BitVec 32)}
    (h01 : DefK6OrigSubset s0 s1) (h12 : DefK6OrigPres s1 s2) : DefK6OrigSubset s0 s2 := by
  intro cid2 hcid2
  have hcid1 : cid2 < (s1[fkhOrigNc]?.getD 0#32).toNat := by rw [← h12.1]; exact hcid2
  obtain ⟨cid0, hcid0, ha01, hs01, hl01⟩ := h01 cid2 hcid1
  obtain ⟨ha12, hs12, hl12⟩ := h12.2.2 cid2 hcid1
  refine ⟨cid0, hcid0, ha12.trans ha01, hs12.trans hs01, fun k hk => ?_⟩
  obtain ⟨k1, hk1, heq1⟩ := hl01 k hk
  obtain ⟨k2, hk2, heq2⟩ := hl12 k1 hk1
  exact ⟨k2, hk2, heq2.trans heq1⟩

private theorem dk6_inv_origSubset_of_pres {scr0 scr scr' : List (BitVec 32)} {mv : Nat}
    (hinv : DefK6Inv scr) (hsub : DefK6OrigSubset scr0 scr) (hbuf' : FidK6BufOk scr')
    (hmv_n : (scr[fkhMaxV]?.getD 0#32).toNat = mv)
    (hmv : scr'[fkhMaxV]? = scr[fkhMaxV]?) (hnv : scr'[fkhNv]? = scr[fkhNv]?)
    (hnc : scr'[fkhNc]? = scr[fkhNc]?) (honc : scr'[fkhOrigNc]? = scr[fkhOrigNc]?)
    (hal : scr'[fkhAlen]? = scr[fkhAlen]?) (hlvl : scr'[fkhLvl]? = scr[fkhLvl]?)
    (hte : scr'[fkhTrlEnd]? = scr[fkhTrlEnd]?) (hinc : scr'[fkhIncons]? = scr[fkhIncons]?)
    (hcl_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat,
      scr'[4224 + 29 * mv + c]? = scr[4224 + 29 * mv + c]? ∧
      scr'[4224 + 33 * mv + c]? = scr[4224 + 33 * mv + c]? ∧
      scr'[4224 + 37 * mv + c]? = scr[4224 + 37 * mv + c]?)
    (har_eq : ∀ k < (scr[fkhAlen]?.getD 0#32).toNat,
      scr'[4224 + 47 * mv + k]? = scr[4224 + 47 * mv + k]?)
    (hlr : ∀ v < (scr[fkhNv]?.getD 0#32).toNat,
      scr'[4224 + v]? = scr[4224 + v]? ∧ scr'[4224 + mv + v]? = scr[4224 + mv + v]?)
    (htrl : ∀ i < (scr[fkhTrlEnd]?.getD 0#32).toNat,
      scr'[4224 + 5 * mv + i]? = scr[4224 + 5 * mv + i]?)
    (hval : ∀ l < 2 * (scr[fkhNv]?.getD 0#32).toNat,
      scr'[4224 + 9 * mv + l]? = scr[4224 + 9 * mv + l]?)
    (hfl : ∀ v < (scr[fkhNv]?.getD 0#32).toNat,
      scr'[4224 + 6 * mv + v]? = scr[4224 + 6 * mv + v]?)
    (hun' : (∀ c < (scr[fkhNc]?.getD 0#32).toNat, dk6Sz scr' c = dk6Sz scr c) → DefK6UnitsOk scr')
    (hw' : (∀ c < (scr[fkhNc]?.getD 0#32).toNat, dk6Sz scr' c = dk6Sz scr c) →
      (∀ c < (scr[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scr c,
        dk6Lit scr' c k = dk6Lit scr c k) → DefK6WatchesOk scr') :
    DefK6Inv scr' ∧ DefK6OrigSubset scr0 scr' := by
  subst hmv_n
  have hsz_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat, dk6Sz scr' c = dk6Sz scr c :=
    fun c hc => by dsimp only [dk6Sz, dk6Meta]; rw [hmv, (hcl_eq c hc).2.1]
  have hlit_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scr c,
      dk6Lit scr' c k = dk6Lit scr c k := fun c hc k hk => by
    have hka := dk6_off_add_lt_of_end (hinv.2.1.2.2.1 c hc).1 hk
    dsimp only [dk6Lit, dk6Off] at hka ⊢; rw [hmv, (hcl_eq c hc).1, Nat.add_assoc, har_eq _ hka]
  have horig : DefK6OrigPres scr scr' := by
    refine ⟨honc, hmv, fun c hc => ?_⟩
    have hlt : c < (scr[fkhNc]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hc hinv.2.1.2.1
    refine ⟨by dsimp only [dk6Aux]; rw [hmv, (hcl_eq c hlt).2.2], hsz_eq c hlt,
      fun k hk => ⟨k, by rw [hsz_eq c hlt]; exact hk, hlit_eq c hlt k hk⟩⟩
  refine ⟨⟨hbuf',
    dk6_clauses_congr hmv hnv hnc honc hal hcl_eq har_eq hinv.2.1,
    hun' hsz_eq, hw' hsz_eq hlit_eq,
    dk6_trail_congr hmv hnv (by rw [hnc]; exact Nat.le_refl _) hlvl hte hinc hlr htrl hval
      (fun c hc => ⟨hsz_eq c hc, fun j hj => ⟨j, hj, hlit_eq c hc j hj⟩,
        fun l ⟨m, hm, hlm⟩ =>
          ⟨m, by rw [hsz_eq c hc]; exact hm, by rw [hlit_eq c hc m hm]; exact hlm⟩⟩)
      hinv.2.2.2.2.1,
    dk6_flagsClean_congr hmv hnv (fun u hu => by rw [hfl u hu]) hinv.2.2.2.2.2⟩,
    dk6_origSubset_of_origPres hsub horig⟩

private theorem dk6_units_of_pres {scr scr' : List (BitVec 32)} {mv : Nat} (hinv : DefK6Inv scr)
    (hmv_n : (scr[fkhMaxV]?.getD 0#32).toNat = mv)
    (hmv : scr'[fkhMaxV]? = scr[fkhMaxV]?) (hnc : scr'[fkhNc]? = scr[fkhNc]?)
    (hnu : scr'[fkhNunits]? = scr[fkhNunits]?)
    (hu : ∀ ui < (scr[fkhNunits]?.getD 0#32).toNat,
      scr'[4224 + 41 * mv + ui]? = scr[4224 + 41 * mv + ui]?)
    (hmeta : ∀ c < (scr[fkhNc]?.getD 0#32).toNat,
      scr'[4224 + 33 * mv + c]? = scr[4224 + 33 * mv + c]?) :
    DefK6UnitsOk scr' := by
  subst hmv_n
  exact dk6_units_congr hmv (by rw [hnc]; exact Nat.le_refl _) hnu hu
    (fun c hc => by rw [hmeta c hc]) hinv.2.2.1

private theorem dk6_watches_of_pres {scr scr' : List (BitVec 32)} {mv : Nat} (hinv : DefK6Inv scr)
    (hmv_n : (scr[fkhMaxV]?.getD 0#32).toNat = mv)
    (hmv : scr'[fkhMaxV]? = scr[fkhMaxV]?) (hnv : scr'[fkhNv]? = scr[fkhNv]?)
    (hnc : scr'[fkhNc]? = scr[fkhNc]?)
    (hht : ∀ l < 2 * (scr[fkhNv]?.getD 0#32).toNat,
      scr'[4224 + 11 * mv + l]? = scr[4224 + 11 * mv + l]? ∧
      scr'[4224 + 45 * mv + l]? = scr[4224 + 45 * mv + l]?)
    (hnb : ∀ w < 2 * (scr[fkhNc]?.getD 0#32).toNat,
      scr'[4224 + 13 * mv + w]? = scr[4224 + 13 * mv + w]? ∧
      scr'[4224 + 21 * mv + w]? = scr[4224 + 21 * mv + w]?)
    (hsz : ∀ c < (scr[fkhNc]?.getD 0#32).toNat, dk6Sz scr' c = dk6Sz scr c)
    (hlit : ∀ c < (scr[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scr c,
      dk6Lit scr' c k = dk6Lit scr c k) :
    DefK6WatchesOk scr' := by
  subst hmv_n
  obtain ⟨chs, hch⟩ := hinv.2.2.2.1
  exact ⟨chs, dk6_watches_congr hmv hnv (by rw [hnc]; exact Nat.le_refl _) hht hnb
    (fun c hc => ⟨hsz c hc, fun h2 =>
      ⟨hlit c hc 0 (Nat.lt_of_lt_of_le (by decide) h2),
       hlit c hc 1 (Nat.lt_of_lt_of_le (by decide) h2)⟩⟩) hch⟩

/-- Preserving `DefK6Inv` and `DefK6OrigSubset` when modifying only `idx` outside all K6 semantic
fields (`idx < 4192`, `idx ∈ {4200..4203}`, `4224 + 2*mv ≤ idx < 4224 + 5*mv`,
or `4224 + 47*mv + alen ≤ idx`). -/
public theorem dk6_inv_origSubset_of_set_irrel {scr0 scr : List (BitVec 32)} {idx : Nat}
    {v : BitVec 32} (hinv : DefK6Inv scr) (hsub : DefK6OrigSubset scr0 scr)
    (hbuf' : FidK6BufOk (scr.set idx v))
    (hirrel : idx < 4192 ∨ (4200 ≤ idx ∧ idx ≤ 4203) ∨
      (4224 + 2 * (scr[fkhMaxV]?.getD 0#32).toNat ≤ idx ∧
        idx < 4224 + 5 * (scr[fkhMaxV]?.getD 0#32).toNat) ∨
      4224 + 47 * (scr[fkhMaxV]?.getD 0#32).toNat + (scr[fkhAlen]?.getD 0#32).toNat ≤ idx) :
    DefK6Inv (scr.set idx v) ∧ DefK6OrigSubset scr0 (scr.set idx v) := by
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  have hnv_le : (scr[fkhNv]?.getD 0#32).toNat ≤ mv := hinv.2.1.1
  have hnc_le : (scr[fkhNc]?.getD 0#32).toNat ≤ 4 * mv := hinv.1.2.2.2.2.1
  have hnu_le : (scr[fkhNunits]?.getD 0#32).toNat ≤ 2 * mv := hinv.2.2.1.1
  have hte_le := hinv.2.2.2.2.1.1
  have hne : ∀ j, j ≠ idx → (scr.set idx v)[j]? = scr[j]? := fun _ h => List.getElem?_set_ne h.symm
  have hhdr : ∀ j, decide ((4192 ≤ j ∧ j < 4200) ∨ (4204 ≤ j ∧ j < 4224)) = true →
      (scr.set idx v)[j]? = scr[j]? := fun j hj => by
    have hj24 : j < 4224 := by
      rcases of_decide_eq_true hj with ⟨_, hhi⟩ | ⟨_, hhi⟩
      · exact Nat.lt_trans hhi (by decide)
      · exact hhi
    apply hne j
    rcases hirrel with hlt | ⟨h1, h2⟩ | ⟨h1, _⟩ | h1
    · rcases of_decide_eq_true hj with ⟨hlo, _⟩ | ⟨hlo, _⟩
      · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hlo)
      · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt (Nat.le_trans (by decide) hlo))
    · rcases of_decide_eq_true hj with ⟨_, hhi⟩ | ⟨hlo, _⟩
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hhi h1)
      · exact Nat.ne_of_gt (Nat.lt_of_le_of_lt h2 (Nat.lt_of_lt_of_le (by decide) hlo))
    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hj24 (Nat.le_trans (Nat.le_add_right _ _) h1))
    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hj24 (Nat.le_trans k_ge4224 h1))
  have hlo2 : ∀ {j}, 4224 ≤ j → j < 4224 + 2 * mv → (scr.set idx v)[j]? = scr[j]? :=
    fun {j} h1 h2 => by
      apply hne j
      rcases hirrel with hlt | ⟨_, hhi⟩ | ⟨hlo, _⟩ | hlo
      · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_trans hlt (by decide)) h1)
      · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hhi (by decide)) h1)
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le h2 hlo)
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le h2 (Nat.le_trans (k_reg_ge_base 2 47 rfl) hlo))
  have hmid : ∀ {j}, 4224 + 5 * mv ≤ j →
      j < 4224 + 47 * mv + (scr[fkhAlen]?.getD 0#32).toNat →
      (scr.set idx v)[j]? = scr[j]? := fun {j} h1 h2 => by
    apply hne j
    rcases hirrel with hlt | ⟨_, hhi⟩ | ⟨_, hhi⟩ | hlo
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_hdr_lt_base (Nat.lt_trans hlt (by decide))) h1)
    · exact Nat.ne_of_gt
        (Nat.lt_of_lt_of_le (k_hdr_lt_base (Nat.lt_of_le_of_lt hhi (by decide))) h1)
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hhi h1)
    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le h2 hlo)
  have hreg : ∀ k c, decide (5 ≤ k) = true → decide (k + c ≤ 47) = true →
      ∀ {x}, x < c * mv → (scr.set idx v)[4224 + k * mv + x]? = scr[4224 + k * mv + x]? :=
    fun k c hlo hhi {_} hx => hmid (k_reg_ge_base 5 k hlo) (k_reg_lt_reg k c 47 hx hhi)
  have hmv := hhdr fkhMaxV rfl; have hnv := hhdr fkhNv rfl; have hnc := hhdr fkhNc rfl
  exact dk6_inv_origSubset_of_pres hinv hsub hbuf' rfl hmv hnv hnc (hhdr fkhOrigNc rfl)
    (hhdr fkhAlen rfl) (hhdr fkhLvl rfl) (hhdr fkhTrlEnd rfl) (hhdr fkhIncons rfl)
    (fun c hc => have hc4 := Nat.lt_of_lt_of_le hc hnc_le
      ⟨hreg 29 4 rfl rfl hc4, hreg 33 4 rfl rfl hc4, hreg 37 4 rfl rfl hc4⟩)
    (fun k hk => hmid (k_reg_ge_base 5 47 rfl) (Nat.add_lt_add_left hk _))
    (fun u hu => have hu' := Nat.lt_of_lt_of_le hu hnv_le
      ⟨hlo2 (Nat.le_add_right _ _) (k_reg0_lt_base 2 hu' rfl),
       hlo2 k_ge4224 (k_reg1_lt_base 2 hu' rfl)⟩)
    (fun i hi => hreg 5 1 rfl rfl
      (k_mul1 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi hte_le) hnv_le)))
    (fun l hl => hreg 9 2 rfl rfl (n_mul_lt_mul hl hnv_le))
    (fun u hu => hreg 6 1 rfl rfl (k_mul1 (Nat.lt_of_lt_of_le hu hnv_le)))
    (fun _ => dk6_units_of_pres hinv rfl hmv hnc (hhdr fkhNunits rfl)
      (fun ui hui => hreg 41 2 rfl rfl (Nat.lt_of_lt_of_le hui hnu_le))
      (fun c hc => hreg 33 4 rfl rfl (Nat.lt_of_lt_of_le hc hnc_le)))
    (dk6_watches_of_pres hinv rfl hmv hnv hnc
      (fun l hl => have hl2 := n_mul_lt_mul hl hnv_le
        ⟨hreg 11 2 rfl rfl hl2, hreg 45 2 rfl rfl hl2⟩)
      (fun w hw => have hw8 := n_2lt8 hw hnc_le
        ⟨hreg 13 8 rfl rfl hw8, hreg 21 8 rfl rfl hw8⟩))

/-- Preserving `DefK6Inv` and `DefK6OrigSubset` across `kissat_def_pick_random`. -/
public theorem dk6_inv_origSubset_of_pickRandom {scr0 scr scr' : List (BitVec 32)}
    (hinv : DefK6Inv scr) (hsub : DefK6OrigSubset scr0 scr) (hbuf' : FidK6BufOk scr')
    (hpres : ∀ idx < scr.length, (idx < fkhGenLo ∨ fkhGenHi < idx) → scr'[idx]? = scr[idx]?) :
    DefK6Inv scr' ∧ DefK6OrigSubset scr0 scr' := by
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  have hfit : 4224 + 47 * mv + (scr[fkhAcap]?.getD 0#32).toNat ≤ scr.length :=
    fidK6BufOk_fit hinv.1
  have hnv_le : (scr[fkhNv]?.getD 0#32).toNat ≤ mv := hinv.2.1.1
  have hnc_le : (scr[fkhNc]?.getD 0#32).toNat ≤ 4 * mv := hinv.1.2.2.2.2.1
  have hal_le := hinv.1.2.2.2.2.2.1
  have hnu_le : (scr[fkhNunits]?.getD 0#32).toNat ≤ 2 * mv := hinv.2.2.1.1
  have hte_le := hinv.2.2.2.2.1.1
  have hhdr : ∀ j, decide (fkhGenHi < j ∧ j < 4224) = true → scr'[j]? = scr[j]? := fun j hj =>
    have ⟨h1, h2⟩ := of_decide_eq_true hj
    hpres j (Nat.lt_of_lt_of_le h2 (Nat.le_trans k_ge4224 hfit)) (Or.inr h1)
  have hreg : ∀ k c, decide (k + c ≤ 47) = true → ∀ {x}, x < c * mv →
      scr'[4224 + k * mv + x]? = scr[4224 + k * mv + x]? := fun k c hk {_} hx =>
    hpres _ (k_reg_lt_len k c hx hfit hk) (Or.inr (k_hdr_lt_reg (by decide)))
  have hmv := hhdr fkhMaxV rfl; have hnv := hhdr fkhNv rfl; have hnc := hhdr fkhNc rfl
  exact dk6_inv_origSubset_of_pres hinv hsub hbuf' rfl hmv hnv hnc (hhdr fkhOrigNc rfl)
    (hhdr fkhAlen rfl) (hhdr fkhLvl rfl) (hhdr fkhTrlEnd rfl) (hhdr fkhIncons rfl)
    (fun c hc => have hc4 := Nat.lt_of_lt_of_le hc hnc_le
      ⟨hreg 29 4 rfl hc4, hreg 33 4 rfl hc4, hreg 37 4 rfl hc4⟩)
    (fun k hk => hpres _ (k_ar_lt_len (Nat.lt_of_lt_of_le hk hal_le) hfit)
      (Or.inr (k_hdr_lt_reg (by decide))))
    (fun u hu => have hu' := Nat.lt_of_lt_of_le hu hnv_le
      ⟨hpres _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (k_reg0_lt_base 47 hu' rfl)
          (Nat.le_add_right _ _)) hfit) (Or.inr (k_hdr_lt_base (by decide))),
       hpres _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (k_reg1_lt_base 47 hu' rfl)
          (Nat.le_add_right _ _)) hfit) (Or.inr (k_hdr_lt_reg (by decide)))⟩)
    (fun i hi => hreg 5 1 rfl (k_mul1 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi hte_le) hnv_le)))
    (fun l hl => hreg 9 2 rfl (n_mul_lt_mul hl hnv_le))
    (fun u hu => hreg 6 1 rfl (k_mul1 (Nat.lt_of_lt_of_le hu hnv_le)))
    (fun _ => dk6_units_of_pres hinv rfl hmv hnc (hhdr fkhNunits rfl)
      (fun ui hui => hreg 41 2 rfl (Nat.lt_of_lt_of_le hui hnu_le))
      (fun c hc => hreg 33 4 rfl (Nat.lt_of_lt_of_le hc hnc_le)))
    (dk6_watches_of_pres hinv rfl hmv hnv hnc
      (fun l hl => have hl2 := n_mul_lt_mul hl hnv_le
        ⟨hreg 11 2 rfl hl2, hreg 45 2 rfl hl2⟩)
      (fun w hw => have hw8 := n_2lt8 hw hnc_le
        ⟨hreg 13 8 rfl hw8, hreg 21 8 rfl hw8⟩))

/-- Semantic invariant for the compaction loop in `kissat_def_kitten_shrink_and_shuffle`. -/
@[expose] public def CompactSem (scr0 scr_pre scr : List (BitVec 32))
    (mv nv onc new_nc dst_off nunits cid : Nat) : Prop :=
  scr[fkhMaxV]? = scr0[fkhMaxV]? ∧
  scr[fkhNv]? = scr0[fkhNv]? ∧
  scr[fkhLvl]?.getD 0#32 = 0#32 ∧
  scr[fkhTrlEnd]?.getD 0#32 = 0#32 ∧
  (∀ v < nv, scr[4224 + v]?.getD 0#32 = 0#32 ∧
    scr[4224 + mv + v]?.getD 0#32 = 0xFFFFFFFF#32) ∧
  (∀ l < 2 * nv, scr[4224 + 9 * mv + l]?.getD 0#32 = 0#32) ∧
  DefK6FlagsClean scr ∧
  (cid < onc → dst_off ≤ dk6Off scr_pre cid) ∧
  dst_off ≤ (scr_pre[fkhAlen]?.getD 0#32).toNat ∧
  (∀ k, dst_off ≤ k → k < (scr_pre[fkhAlen]?.getD 0#32).toNat →
    scr[4224 + 47 * mv + k]? = scr_pre[4224 + 47 * mv + k]?) ∧
  (∀ c < new_nc,
    dk6Off scr c + dk6Sz scr c ≤ dst_off ∧ ¬ dk6IsLrn scr c ∧
    (∀ k < dk6Sz scr c, dk6Lit scr c k < 2 * nv) ∧
    ∃ c0 < onc, dk6Aux scr c = dk6Aux scr0 c0 ∧ dk6Sz scr c = dk6Sz scr0 c0 ∧
      ∀ k < dk6Sz scr0 c0, dk6Lit scr c k = dk6Lit scr0 c0 k) ∧
  (∀ c1 c2, c1 < c2 → c2 < new_nc → dk6Off scr c1 + dk6Sz scr c1 ≤ dk6Off scr c2) ∧
  (∀ u < nunits,
    let c := (scr[4224 + 41 * mv + u]?.getD 0#32).toNat
    c < new_nc ∧ dk6Sz scr c = 1) ∧
  (let inc := scr[fkhIncons]?.getD 0xFFFFFFFF#32
   inc ≠ 0xFFFFFFFF#32 → inc.toNat < new_nc ∧ dk6Sz scr inc.toNat = 0) ∧
  (∃ chains, DefK6WatchesOkWith scr chains ∧ ∀ w ∈ chains.flatten, w < 2 * new_nc)

/-- Initial `CompactSem` before compaction (`new_nc = dst_off = nunits = cid = 0`). -/
public theorem compactSem_init {scr0 scr_pre : List (BitVec 32)} {mv nv onc : Nat}
    (_hinv0 : DefK6Inv scr0)
    (hmv0 : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnv0 : (scr0[fkhNv]?.getD 0#32).toNat = nv)
    (_honc0 : (scr0[fkhOrigNc]?.getD 0#32).toNat = onc)
    (hmv : scr_pre[fkhMaxV]? = scr0[fkhMaxV]?)
    (hnv : scr_pre[fkhNv]? = scr0[fkhNv]?)
    (_hnc : scr_pre[fkhNc]? = scr0[fkhNc]?)
    (_honc : scr_pre[fkhOrigNc]? = scr0[fkhOrigNc]?)
    (_halen : scr_pre[fkhAlen]? = scr0[fkhAlen]?)
    (hlvl : scr_pre[fkhLvl]?.getD 0#32 = 0#32)
    (hte : scr_pre[fkhTrlEnd]?.getD 0#32 = 0#32)
    (hinc : scr_pre[fkhIncons]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hlr : ∀ v < nv, scr_pre[4224 + v]?.getD 0#32 = 0#32 ∧
      scr_pre[4224 + mv + v]?.getD 0#32 = 0xFFFFFFFF#32)
    (hvw : ∀ l < 2 * nv, scr_pre[4224 + 9 * mv + l]?.getD 0#32 = 0#32 ∧
      scr_pre[4224 + 11 * mv + l]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 ∧
      scr_pre[4224 + 45 * mv + l]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hfl : DefK6FlagsClean scr_pre) :
    CompactSem scr0 scr_pre scr_pre mv nv onc 0 0 0 0 := by
  refine ⟨hmv, hnv, hlvl, hte, hlr, fun l hl => (hvw l hl).1, hfl,
    fun _ => Nat.zero_le _, Nat.zero_le _, fun _ _ _ => rfl,
    fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), fun h => absurd hinc h,
    List.replicate (2 * nv) [], ?_, ?_⟩
  · have hmv_p : (scr_pre[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hmv, hmv0]
    have hnv_p : (scr_pre[fkhNv]?.getD 0#32).toNat = nv := by rw [hnv, hnv0]
    dsimp only [DefK6WatchesOkWith]
    rw [hmv_p, hnv_p]
    refine ⟨by simp, by simp [List.flatten_replicate_nil], fun l hl => ?_,
      fun l hl w hw => by simp [hl] at hw,
      fun l1 hl1 _ _ w1 hw1 => by simp [hl1] at hw1⟩
    simp only [List.getElem?_replicate, hl, ite_true, Option.getD_some, List.getLast?_nil]
    rw [(hvw l hl).2.1, (hvw l hl).2.2]
    exact ⟨.nil, rfl⟩
  · simp [List.flatten_replicate_nil]

/-- Pure helper: `CompactSem` advances `cid → cid + 1` when skipping a non-core clause. -/
public theorem compactSem_skip {scr0 scr_pre scr : List (BitVec 32)}
    {mv nv onc new_nc dst_off nunits cid : Nat}
    (hcl_pre : DefK6ClausesOk scr_pre) (honc_pre : (scr_pre[fkhOrigNc]?.getD 0#32).toNat = onc)
    (hcs : CompactSem scr0 scr_pre scr mv nv onc new_nc dst_off nunits cid)
    (hcid : cid < onc) :
    CompactSem scr0 scr_pre scr mv nv onc new_nc dst_off nunits (cid + 1) := by
  refine ⟨hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1, hcs.2.2.2.2.1, hcs.2.2.2.2.2.1,
    hcs.2.2.2.2.2.2.1, fun hcid1 => ?_, hcs.2.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2.2.1,
    hcs.2.2.2.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have h1 := hcs.2.2.2.2.2.2.2.1 hcid
  have hnc_ge : onc ≤ (scr_pre[fkhNc]?.getD 0#32).toNat := by rw [← honc_pre]; exact hcl_pre.2.1
  have h2 := hcl_pre.2.2.2 cid (cid + 1) (Nat.lt_succ_self cid) (Nat.lt_of_lt_of_le hcid1 hnc_ge)
  have h3 : dk6Off scr_pre cid ≤ dk6End scr_pre cid := by
    unfold dk6End; split
    · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    · exact Nat.le_add_right _ _
  exact Nat.le_trans h1 (Nat.le_trans h3 h2)

private theorem compactSem_watches_of_pres {scr0 scr_pre scr scr' : List (BitVec 32)}
    {mv nv onc nc dst_off nunits cid : Nat}
    (hmv0 : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hcs : CompactSem scr0 scr_pre scr mv nv onc nc dst_off nunits cid)
    (hmv : scr'[fkhMaxV]? = scr[fkhMaxV]?) (hnv : scr'[fkhNv]? = scr[fkhNv]?)
    (hnc : scr'[fkhNc]? = scr[fkhNc]?)
    (hht : ∀ l < 2 * (scr[fkhNv]?.getD 0#32).toNat,
      scr'[4224 + 11 * mv + l]? = scr[4224 + 11 * mv + l]? ∧
      scr'[4224 + 45 * mv + l]? = scr[4224 + 45 * mv + l]?)
    (hnb : ∀ w < 2 * nc,
      scr'[4224 + 13 * mv + w]? = scr[4224 + 13 * mv + w]? ∧
      scr'[4224 + 21 * mv + w]? = scr[4224 + 21 * mv + w]?)
    (hsz : ∀ c < nc, dk6Sz scr' c = dk6Sz scr c)
    (hlit : ∀ c < nc, ∀ k < dk6Sz scr c, dk6Lit scr' c k = dk6Lit scr c k) :
    ∃ chains, DefK6WatchesOkWith scr' chains ∧ ∀ w ∈ chains.flatten, w < 2 * nc := by
  have hmv_s : (scr[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hcs.1, hmv0]
  obtain ⟨chs, hch, hw_lt⟩ := hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨chs, ?_, hw_lt⟩
  dsimp only [DefK6WatchesOkWith] at hch ⊢
  rw [hmv, hnv, hnc, hmv_s]; rw [hmv_s] at hch
  refine ⟨hch.1, hch.2.1, fun l hl => ?_, fun l hl w hw => ?_,
    fun l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne hdiv => ?_⟩
  · have ⟨h1, h2⟩ := hch.2.2.1 l hl
    rw [(hht l hl).1, (hht l hl).2]
    exact ⟨dk6_wchain_congr (fun w hmem =>
      (hnb w (hw_lt w (dk6_wmem_flatten (hch.1.symm ▸ hl) hmem))).1) h1, h2⟩
  · have hw_b := hw_lt w (dk6_wmem_flatten (hch.1.symm ▸ hl) hw)
    have hw0 := hch.2.2.2.1 l hl w hw; have hc_lt := n_div2_lt hw_b
    rw [hsz _ hc_lt, hlit _ hc_lt 0 (Nat.lt_of_lt_of_le (by decide) hw0.2.1),
      hlit _ hc_lt 1 (Nat.lt_of_lt_of_le (by decide) hw0.2.1), (hnb w hw_b).2]
    exact hw0
  · have hw_b := hw_lt w1 (dk6_wmem_flatten (hch.1.symm ▸ hl1) hw1)
    have hw10 := hch.2.2.2.1 l1 hl1 w1 hw1; have hc_lt := n_div2_lt hw_b
    rw [hlit _ hc_lt 0 (Nat.lt_of_lt_of_le (by decide) hw10.2.1),
      hlit _ hc_lt 1 (Nat.lt_of_lt_of_le (by decide) hw10.2.1)]
    exact hch.2.2.2.2 l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne hdiv

/-- Pure helper: shifting clause `cid`'s literals into `[dst_off .. dst_off + sz)` preserves all
non-arena entries, all compacted clauses `< new_nc`, and all arena entries `≥ src_off + sz`. -/
public theorem compactSem_after_cls {scr0 scr_pre scr1 scr2 scr3 : List (BitVec 32)}
    {mv nv onc new_nc dst_off nunits cid : Nat} {dst_v sz aux : BitVec 32}
    (hinv0 : DefK6Inv scr0) (hcl_pre : DefK6ClausesOk scr_pre)
    (hmv0 : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnv0 : (scr0[fkhNv]?.getD 0#32).toNat = nv)
    (honc0 : (scr0[fkhOrigNc]?.getD 0#32).toNat = onc)
    (hpre_eq : scr_pre[fkhMaxV]? = scr0[fkhMaxV]? ∧ scr_pre[fkhOrigNc]? = scr0[fkhOrigNc]? ∧
      (∀ c < onc, scr_pre[4224 + 29 * mv + c]? = scr0[4224 + 29 * mv + c]? ∧
        scr_pre[4224 + 33 * mv + c]? = scr0[4224 + 33 * mv + c]? ∧
        scr_pre[4224 + 37 * mv + c]? = scr0[4224 + 37 * mv + c]?) ∧
      (∀ k < (scr0[fkhAlen]?.getD 0#32).toNat,
        scr_pre[4224 + 47 * mv + k]? = scr0[4224 + 47 * mv + k]?))
    (hpre_al : scr_pre[fkhAlen]? = scr0[fkhAlen]?)
    (hmv_lo : 256 ≤ mv) (hnc_lt : new_nc < 4 * mv) (hnu_4 : nunits ≤ 4 * mv)
    (hcid : cid < onc) (_hnc_cid : new_nc ≤ cid)
    (hlen2 : 4224 + 47 * mv + (scr_pre[fkhAlen]?.getD 0#32).toNat ≤ scr2.length)
    (hcs1 : CompactSem scr0 scr_pre scr1 mv nv onc new_nc dst_off nunits cid)
    (hscr12_ne : ∀ idx, idx < 4224 + 47 * mv + dst_off → scr2[idx]? = scr1[idx]?)
    (hscr12_hi : ∀ k, dst_off + sz.toNat ≤ k →
      scr2[4224 + 47 * mv + k]? = scr1[4224 + 47 * mv + k]?)
    (hscr12_cp : ∀ m < dk6Sz scr_pre cid,
      scr2[4224 + 47 * mv + dst_off + m]? = scr_pre[4224 + 47 * mv + dk6Off scr_pre cid + m]?)
    (hdst_v : dst_v.toNat = dst_off)
    (hsz_eq : sz.toNat = dk6Sz scr_pre cid) (hsz_lt : sz.toNat < 65536)
    (haux_eq : aux.toNat = dk6Aux scr_pre cid)
    (hscr3 : scr3 = ((scr2.set (4224 + 29 * mv + new_nc) dst_v).set
      (4224 + 33 * mv + new_nc) sz).set (4224 + 37 * mv + new_nc) aux) :
    scr3[fkhMaxV]? = scr0[fkhMaxV]? ∧ scr3[fkhNv]? = scr0[fkhNv]? ∧
    scr3[fkhLvl]?.getD 0#32 = 0#32 ∧ scr3[fkhTrlEnd]?.getD 0#32 = 0#32 ∧
    (∀ v < nv, scr3[4224 + v]?.getD 0#32 = 0#32 ∧
      scr3[4224 + mv + v]?.getD 0#32 = 0xFFFFFFFF#32) ∧
    (∀ l < 2 * nv, scr3[4224 + 9 * mv + l]?.getD 0#32 = 0#32) ∧
    DefK6FlagsClean scr3 ∧
    (cid + 1 < onc → dst_off + sz.toNat ≤ dk6Off scr_pre (cid + 1)) ∧
    dst_off + sz.toNat ≤ (scr_pre[fkhAlen]?.getD 0#32).toNat ∧
    (∀ k, dst_off + sz.toNat ≤ k → k < (scr_pre[fkhAlen]?.getD 0#32).toNat →
      scr3[4224 + 47 * mv + k]? = scr_pre[4224 + 47 * mv + k]?) ∧
    (∀ c < new_nc + 1,
      dk6Off scr3 c + dk6Sz scr3 c ≤ dst_off + sz.toNat ∧ ¬ dk6IsLrn scr3 c ∧
      (∀ k < dk6Sz scr3 c, dk6Lit scr3 c k < 2 * nv) ∧
      ∃ c0 < onc, dk6Aux scr3 c = dk6Aux scr0 c0 ∧ dk6Sz scr3 c = dk6Sz scr0 c0 ∧
        ∀ k < dk6Sz scr0 c0, dk6Lit scr3 c k = dk6Lit scr0 c0 k) ∧
    (∀ c1 c2, c1 < c2 → c2 < new_nc + 1 → dk6Off scr3 c1 + dk6Sz scr3 c1 ≤ dk6Off scr3 c2) ∧
    (∀ u < nunits,
      let c := (scr3[4224 + 41 * mv + u]?.getD 0#32).toNat
      c < new_nc + 1 ∧ dk6Sz scr3 c = 1) ∧
    (let inc := scr3[fkhIncons]?.getD 0xFFFFFFFF#32
     inc ≠ 0xFFFFFFFF#32 → inc.toNat < new_nc + 1 ∧ dk6Sz scr3 inc.toNat = 0) ∧
    (∃ chains, DefK6WatchesOkWith scr3 chains ∧ ∀ w ∈ chains.flatten, w < 2 * new_nc) ∧
    (dk6Off scr3 new_nc = dst_off ∧ dk6Sz scr3 new_nc = sz.toNat ∧
      ∀ m < sz.toNat, dk6Lit scr3 new_nc m < 2 * nv) := by
  have _ := hmv_lo
  have hmv_pre : (scr_pre[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hpre_eq.1, hmv0]
  have honc_pre : (scr_pre[fkhOrigNc]?.getD 0#32).toNat = onc := by rw [hpre_eq.2.1, honc0]
  have hnc_pre_ge : onc ≤ (scr_pre[fkhNc]?.getD 0#32).toNat := by rw [← honc_pre]; exact hcl_pre.2.1
  have hcid_nc : cid < (scr_pre[fkhNc]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hcid hnc_pre_ge
  have hcid_nc0 : cid < (scr0[fkhNc]?.getD 0#32).toNat :=
    Nat.lt_of_lt_of_le (by rw [honc0]; exact hcid) hinv0.2.1.2.1
  have hcid_nlrn : ¬ dk6IsLrn scr_pre cid := by
    have h0 := (hinv0.2.1.2.2.1 cid hcid_nc0).2.2.1.mp (by rw [honc0]; exact hcid)
    dsimp only [dk6IsLrn, dk6Meta] at h0 ⊢
    rw [hmv_pre, (hpre_eq.2.2.1 cid hcid).2.1, ← hmv0]; exact h0
  have hcid_end : dk6End scr_pre cid = dk6Off scr_pre cid + dk6Sz scr_pre cid := by
    unfold dk6End; split <;> first | exact absurd ‹_› hcid_nlrn | rfl
  have hcid_al : dk6Off scr_pre cid + dk6Sz scr_pre cid ≤ (scr_pre[fkhAlen]?.getD 0#32).toNat := by
    rw [← hcid_end]; exact (hcl_pre.2.2.1 cid hcid_nc).1
  have hdst_le_src : dst_off ≤ dk6Off scr_pre cid := hcs1.2.2.2.2.2.2.2.1 hcid
  have hne3 : ∀ j, j ≠ 4224 + 29 * mv + new_nc → j ≠ 4224 + 33 * mv + new_nc →
      j ≠ 4224 + 37 * mv + new_nc → scr3[j]? = scr2[j]? := fun _ h1 h2 h3 => by
    rw [hscr3, List.getElem?_set_ne h3.symm, List.getElem?_set_ne h2.symm,
      List.getElem?_set_ne h1.symm]
  have hlo3 : ∀ j < 4224 + 47 * mv + dst_off, j ≠ 4224 + 29 * mv + new_nc →
      j ≠ 4224 + 33 * mv + new_nc → j ≠ 4224 + 37 * mv + new_nc → scr3[j]? = scr1[j]? :=
    fun j hj h1 h2 h3 => (hne3 j h1 h2 h3).trans (hscr12_ne j hj)
  have hlt29 : ∀ {j}, j < 4224 + 29 * mv → scr3[j]? = scr1[j]? := fun {j} hj =>
    hlo3 j (Nat.lt_of_lt_of_le hj (k_reg_ge_base 29 47 rfl))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj (k_reg_ge_base 29 33 rfl)))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj (k_reg_ge_base 29 37 rfl)))
  have h41_47 : ∀ {j}, 4224 + 41 * mv ≤ j → j < 4224 + 47 * mv → scr3[j]? = scr1[j]? :=
    fun {j} h1 h2 =>
      hlo3 j (Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _))
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base 29 4 41 hnc_lt rfl) h1))
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base 33 4 41 hnc_lt rfl) h1))
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base 37 4 41 hnc_lt rfl) h1))
  have hne_ar : ∀ k, scr3[4224 + 47 * mv + k]? = scr2[4224 + 47 * mv + k]? := fun _ =>
    hne3 _ (k_reg_ne_hi 29 4 47 hnc_lt rfl) (k_reg_ne_hi 33 4 47 hnc_lt rfl)
      (k_reg_ne_hi 37 4 47 hnc_lt rfl)
  have hhdr : ∀ j, decide (j < 4224) = true → scr3[j]? = scr1[j]? := fun _ hj =>
    hlt29 (k_hdr_lt_base (of_decide_eq_true hj))
  have hmv3 : scr3[fkhMaxV]? = scr0[fkhMaxV]? := (hhdr fkhMaxV rfl).trans hcs1.1
  have hnv3 : scr3[fkhNv]? = scr0[fkhNv]? := (hhdr fkhNv rfl).trans hcs1.2.1
  have hmv3_n : (scr3[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hmv3, hmv0]
  have hmv1_n : (scr1[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hcs1.1, hmv0]
  have hnv_le : nv ≤ mv := by rw [← hnv0, ← hmv0]; exact hinv0.2.1.1
  have hoff_new : dk6Off scr3 new_nc = dst_off := by
    dsimp only [dk6Off]
    rw [hmv3_n, hscr3, List.getElem?_set_ne (k_reg_ne_hi 29 4 37 hnc_lt rfl),
      List.getElem?_set_ne (k_reg_ne_hi 29 4 33 hnc_lt rfl),
      List.getElem?_set_self (k_reg_lt_len 29 4 hnc_lt hlen2 rfl), Option.getD_some, hdst_v]
  have hmeta_new : dk6Meta scr3 new_nc = sz := by
    dsimp only [dk6Meta]
    rw [hmv3_n, hscr3, List.getElem?_set_ne (k_reg_ne_hi 33 4 37 hnc_lt rfl),
      List.getElem?_set_self (by rw [List.length_set]; exact k_reg_lt_len 33 4 hnc_lt hlen2 rfl),
      Option.getD_some]
  have hsz_new : dk6Sz scr3 new_nc = sz.toNat := by
    dsimp only [dk6Sz]; rw [hmeta_new]; exact shrink_and_16_id hsz_lt
  have haux_new : dk6Aux scr3 new_nc = aux.toNat := by
    dsimp only [dk6Aux]
    rw [hmv3_n, hscr3, List.getElem?_set_self
      (by simp only [List.length_set]; exact k_reg_lt_len 37 4 hnc_lt hlen2 rfl), Option.getD_some]
  have hsz_p0 : dk6Sz scr_pre cid = dk6Sz scr0 cid := by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv_pre, hmv0, (hpre_eq.2.2.1 cid hcid).2.1]
  have haux_p0 : dk6Aux scr_pre cid = dk6Aux scr0 cid := by
    dsimp only [dk6Aux]; rw [hmv_pre, hmv0, (hpre_eq.2.2.1 cid hcid).2.2]
  have hlit_new : ∀ m < sz.toNat, dk6Lit scr3 new_nc m = dk6Lit scr0 cid m := fun m hm => by
    dsimp only [dk6Lit]
    rw [hmv3_n, hoff_new, Nat.add_assoc, hne_ar (dst_off + m), ← Nat.add_assoc,
      hscr12_cp m (hsz_eq ▸ hm)]
    have hoff_p0 : dk6Off scr_pre cid = dk6Off scr0 cid := by
      dsimp only [dk6Off]; rw [hmv_pre, hmv0, (hpre_eq.2.2.1 cid hcid).1]
    have hka : dk6Off scr0 cid + m < (scr0[fkhAlen]?.getD 0#32).toNat := by
      rw [← hoff_p0, ← hpre_al]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hsz_eq ▸ hm) _) hcid_al
    rw [hoff_p0, Nat.add_assoc, hpre_eq.2.2.2 _ hka, ← Nat.add_assoc, hmv0]
  have hlit_new_lt : ∀ m < sz.toNat, dk6Lit scr3 new_nc m < 2 * nv := fun m hm => by
    rw [hlit_new m hm, ← hnv0]
    exact (hinv0.2.1.2.2.1 cid hcid_nc0).2.1 m (hsz_p0 ▸ hsz_eq ▸ hm)
  have hold_cl : ∀ c < new_nc,
      dk6Off scr3 c = dk6Off scr1 c ∧ dk6Meta scr3 c = dk6Meta scr1 c ∧
      dk6Aux scr3 c = dk6Aux scr1 c := fun c hc => by
    have hc4 : c < 4 * mv := Nat.lt_trans hc hnc_lt
    have hne_c : c ≠ new_nc := Nat.ne_of_lt hc
    dsimp only [dk6Off, dk6Meta, dk6Aux]
    rw [hmv3_n, hmv1_n,
      hlo3 _ (k_reg_lt_reg 29 4 47 hc4 rfl) (k_reg_same_ne hne_c)
        (k_reg_ne_lo 29 4 33 hc4 rfl) (k_reg_ne_lo 29 4 37 hc4 rfl),
      hlo3 _ (k_reg_lt_reg 33 4 47 hc4 rfl) (k_reg_ne_hi 29 4 33 hnc_lt rfl)
        (k_reg_same_ne hne_c) (k_reg_ne_lo 33 4 37 hc4 rfl),
      hlo3 _ (k_reg_lt_reg 37 4 47 hc4 rfl) (k_reg_ne_hi 29 4 37 hnc_lt rfl)
        (k_reg_ne_hi 33 4 37 hnc_lt rfl) (k_reg_same_ne hne_c)]
    exact ⟨rfl, rfl, rfl⟩
  have hold_sz : ∀ c < new_nc, dk6Sz scr3 c = dk6Sz scr1 c :=
    fun c hc => by dsimp only [dk6Sz]; rw [(hold_cl c hc).2.1]
  have hold_lit : ∀ c < new_nc, ∀ k < dk6Sz scr1 c, dk6Lit scr3 c k = dk6Lit scr1 c k :=
    fun c hc k hk => by
      have hce := (hcs1.2.2.2.2.2.2.2.2.2.2.1 c hc).1
      dsimp only [dk6Lit]
      rw [hmv3_n, hmv1_n, (hold_cl c hc).1, Nat.add_assoc, hne_ar (dk6Off scr1 c + k),
        hscr12_ne _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hce) _),
        ← Nat.add_assoc]
  refine ⟨hmv3, hnv3,
    by rw [hhdr fkhLvl rfl]; exact hcs1.2.2.1,
    by rw [hhdr fkhTrlEnd rfl]; exact hcs1.2.2.2.1,
    fun v hv => by
      have hv' := Nat.lt_of_lt_of_le hv hnv_le
      rw [hlt29 (k_reg0_lt_base 29 hv' rfl), hlt29 (k_reg1_lt_base 29 hv' rfl)]
      exact hcs1.2.2.2.2.1 v hv,
    fun l hl => by
      rw [hlt29 (k_reg_lt_base 9 2 29 (n_mul_lt_mul hl hnv_le) rfl)]
      exact hcs1.2.2.2.2.2.1 l hl,
    dk6_flagsClean_congr (by rw [hmv3, hcs1.1]) (by rw [hnv3, hcs1.2.1]) (fun v hv => by
      rw [hcs1.2.1, hnv0] at hv
      rw [hcs1.1, hmv0, hlt29 (k_reg_lt_base 6 1 29 (k_mul1 (Nat.lt_of_lt_of_le hv hnv_le)) rfl)])
      hcs1.2.2.2.2.2.2.1,
    fun hcid1 => by
      have h2 := hcl_pre.2.2.2 cid (cid + 1) (Nat.lt_succ_self cid)
        (Nat.lt_of_lt_of_le hcid1 hnc_pre_ge)
      rw [hcid_end] at h2
      exact Nat.le_trans (Nat.add_le_add_right hdst_le_src _) (hsz_eq ▸ h2),
    Nat.le_trans (Nat.add_le_add_right hdst_le_src _) (hsz_eq ▸ hcid_al),
    fun k hk1 hk2 => by
      rw [hne_ar k, hscr12_hi k hk1]
      exact hcs1.2.2.2.2.2.2.2.2.2.1 k (Nat.le_trans (Nat.le_add_right _ _) hk1) hk2,
    fun c hc => ?_, fun c1 c2 h12 h2 => ?_, fun u hu => ?_, fun hinc => ?_, ?_,
    ⟨hoff_new, hsz_new, hlit_new_lt⟩⟩
  · by_cases hce : c = new_nc
    · subst hce
      refine ⟨by rw [hoff_new, hsz_new]; exact Nat.le_refl _, by
        dsimp only [dk6IsLrn]; rw [hmeta_new]
        exact fun h => h (shrink_and_core_zero_of_lt hsz_lt),
        fun k hk => hlit_new_lt k (by rw [hsz_new] at hk; exact hk),
        cid, hcid, by rw [haux_new, haux_eq, haux_p0], by rw [hsz_new, hsz_eq, hsz_p0],
        fun k hk => hlit_new k (by rw [hsz_eq, hsz_p0]; exact hk)⟩
    · have hclt : c < new_nc := n_lt_of_lt_succ_ne hc hce
      have ho := hcs1.2.2.2.2.2.2.2.2.2.2.1 c hclt
      refine ⟨by
          rw [(hold_cl c hclt).1, hold_sz c hclt]; exact Nat.le_trans ho.1 (Nat.le_add_right _ _),
        by dsimp only [dk6IsLrn]; rw [(hold_cl c hclt).2.1]; exact ho.2.1,
        fun k hk => by
          rw [hold_sz c hclt] at hk; rw [hold_lit c hclt k hk]; exact ho.2.2.1 k hk, ?_⟩
      obtain ⟨c0, hc0, ha0, hs0, hl0⟩ := ho.2.2.2
      exact ⟨c0, hc0, by rw [(hold_cl c hclt).2.2]; exact ha0,
        by rw [hold_sz c hclt]; exact hs0,
        fun k hk => by rw [hold_lit c hclt k (by rw [hs0]; exact hk)]; exact hl0 k hk⟩
  · by_cases hc2 : c2 = new_nc
    · subst hc2
      have h1 := (hcs1.2.2.2.2.2.2.2.2.2.2.1 c1 h12).1
      rw [(hold_cl c1 h12).1, hold_sz c1 h12, hoff_new]; exact h1
    · have hc2' : c2 < new_nc := n_lt_of_lt_succ_ne h2 hc2
      have hc1' : c1 < new_nc := Nat.lt_trans h12 hc2'
      rw [(hold_cl c1 hc1').1, hold_sz c1 hc1', (hold_cl c2 hc2').1]
      exact hcs1.2.2.2.2.2.2.2.2.2.2.2.1 c1 c2 h12 hc2'
  · rw [h41_47 (k_reg_ge_base 41 41 rfl) (k_reg_lt_base 41 4 47 (Nat.lt_of_lt_of_le hu hnu_4) rfl)]
    have ⟨hlt, hsz1⟩ := hcs1.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu
    exact ⟨Nat.lt_succ_of_lt hlt, by rw [hold_sz _ hlt]; exact hsz1⟩
  · rw [hhdr fkhIncons rfl] at hinc ⊢
    have ⟨hlt, hsz0⟩ := hcs1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hinc
    exact ⟨Nat.lt_succ_of_lt hlt, by rw [hold_sz _ hlt]; exact hsz0⟩
  · exact compactSem_watches_of_pres hmv0 hcs1 (hhdr fkhMaxV rfl) (hhdr fkhNv rfl)
      (hhdr fkhNc rfl)
      (fun l hl => by
        rw [hcs1.2.1, hnv0] at hl; have hl2 := n_mul_lt_mul hl hnv_le
        exact ⟨hlt29 (k_reg_lt_base 11 2 29 hl2 rfl),
          h41_47 (k_reg_ge_base 41 45 rfl) (k_reg_lt_base 45 2 47 hl2 rfl)⟩)
      (fun w hw => have hw8 := n_2lt8 hw (Nat.le_of_lt hnc_lt)
        ⟨hlt29 (k_reg_lt_base 13 8 29 hw8 rfl), hlt29 (k_reg_lt_base 21 8 29 hw8 rfl)⟩)
      hold_sz hold_lit

/-- After compaction finishes and writes `nc = orig_nc = new_nc`, `alen = dst_off`, `nunits = nu`,
`CompactSem` yields full `DefK6Inv` and `DefK6OrigSubset`. -/
public theorem compactSem_finish {scr0 scr_pre scr1 scrf : List (BitVec 32)}
    {mv nv onc : Nat} {new_nc_v dst_v nu_v : BitVec 32}
    (hinv0 : DefK6Inv scr0)
    (hmv0 : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnv0 : (scr0[fkhNv]?.getD 0#32).toNat = nv)
    (honc0 : (scr0[fkhOrigNc]?.getD 0#32).toNat = onc)
    (honc_2mv : onc ≤ 2 * mv) (hnc_le : new_nc_v.toNat ≤ onc) (hnu_le : nu_v.toNat ≤ new_nc_v.toNat)
    (hbuf_f : FidK6BufOk scrf)
    (hcs : CompactSem scr0 scr_pre scr1 mv nv onc new_nc_v.toNat dst_v.toNat nu_v.toNat onc)
    (hscrf : scrf = (((scr1.set 4193 new_nc_v).set 4194 new_nc_v).set 4206 dst_v).set 4211 nu_v) :
    DefK6Inv scrf ∧ DefK6OrigSubset scr0 scrf := by
  subst hscrf
  have hmin := fidK6BufOk_min_len hbuf_f
  simp only [List.length_set] at hmin
  have hnv_le : nv ≤ mv := by rw [← hnv0, ← hmv0]; exact hinv0.2.1.1
  let sf := (((scr1.set 4193 new_nc_v).set 4194 new_nc_v).set 4206 dst_v).set 4211 nu_v
  obtain ⟨_, hne, hge, hnc_s, honc_s, hal_s, hnu_s⟩ :=
    finish_set4_props (new_nc_v := new_nc_v) (dst_v := dst_v) (nu_v := nu_v)
      (Nat.le_trans (by decide) hmin)
  have hmv_f : sf[fkhMaxV]? = scr0[fkhMaxV]? :=
    (hne fkhMaxV (by decide) (by decide) (by decide) (by decide)).trans hcs.1
  have hnv_f : sf[fkhNv]? = scr0[fkhNv]? :=
    (hne fkhNv (by decide) (by decide) (by decide) (by decide)).trans hcs.2.1
  have hnc_f : sf[fkhNc]?.getD 0#32 = new_nc_v := by rw [hnc_s, Option.getD_some]
  have honc_f : sf[fkhOrigNc]?.getD 0#32 = new_nc_v := by rw [honc_s, Option.getD_some]
  have hal_f : sf[fkhAlen]?.getD 0#32 = dst_v := by rw [hal_s, Option.getD_some]
  have hnu_f : sf[fkhNunits]?.getD 0#32 = nu_v := by rw [hnu_s, Option.getD_some]
  have hmv_fn : (sf[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hmv_f, hmv0]
  have hmv_1n : (scr1[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hcs.1, hmv0]
  have hcl_eq : ∀ c,
      dk6Off sf c = dk6Off scr1 c ∧ dk6Meta sf c = dk6Meta scr1 c ∧
      dk6Aux sf c = dk6Aux scr1 c := fun c => by
    dsimp only [dk6Off, dk6Meta, dk6Aux]
    rw [hmv_fn, hmv_1n, hge _ k_ge4224, hge _ k_ge4224, hge _ k_ge4224]; exact ⟨rfl, rfl, rfl⟩
  have hsz_eq : ∀ c, dk6Sz sf c = dk6Sz scr1 c :=
    fun c => by dsimp only [dk6Sz]; rw [(hcl_eq c).2.1]
  have hlit_eq : ∀ c k, dk6Lit sf c k = dk6Lit scr1 c k := fun c k => by
    dsimp only [dk6Lit]
    rw [hmv_fn, hmv_1n, (hcl_eq c).1, hge _ (Nat.le_trans k_ge4224 (Nat.le_add_right _ _))]
  have hcl_ok : DefK6ClausesOk sf := by
    dsimp only [DefK6ClausesOk]
    rw [hmv_f, hmv0, hnv_f, hnv0, hnc_f, honc_f, hal_f]
    have hend_eq : ∀ c < new_nc_v.toNat,
        ¬ dk6IsLrn sf c ∧ dk6End sf c = dk6Off scr1 c + dk6Sz scr1 c := fun c hc => by
      have hnlrn : ¬ dk6IsLrn sf c := by
        dsimp only [dk6IsLrn]; rw [(hcl_eq c).2.1]; exact (hcs.2.2.2.2.2.2.2.2.2.2.1 c hc).2.1
      refine ⟨hnlrn, ?_⟩
      unfold dk6End; split
      · exact absurd ‹_› hnlrn
      · rw [(hcl_eq c).1, hsz_eq c, Nat.add_zero]
    refine ⟨hnv_le, Nat.le_refl _, fun c hc => ?_, fun c1 c2 h12 h2 => ?_⟩
    · have ho := hcs.2.2.2.2.2.2.2.2.2.2.1 c hc
      have ⟨hnlrn, hend⟩ := hend_eq c hc
      refine ⟨by rw [hend]; exact ho.1,
        fun k hk => by rw [hsz_eq c] at hk; rw [hlit_eq c k]; exact ho.2.2.1 k hk,
        ⟨fun _ => hnlrn, fun _ => hc⟩, fun h => absurd h hnlrn⟩
    · rw [(hend_eq c1 (Nat.lt_trans h12 h2)).2, (hcl_eq c2).1]
      exact hcs.2.2.2.2.2.2.2.2.2.2.2.1 c1 c2 h12 h2
  have hun_ok : DefK6UnitsOk sf := by
    dsimp only [DefK6UnitsOk]
    rw [hmv_f, hmv0, hnc_f, hnu_f]
    refine ⟨Nat.le_trans hnu_le (Nat.le_trans hnc_le
      (Nat.le_trans honc_2mv (Nat.mul_le_mul_right mv (by decide)))), fun u hu => ?_⟩
    rw [hge _ k_ge4224, hsz_eq]; exact hcs.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu
  have hw_ok : DefK6WatchesOk sf := by
    obtain ⟨chs, hch, hw_lt⟩ := hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨chs, ?_⟩
    dsimp only [DefK6WatchesOkWith] at hch ⊢
    rw [hmv_f, hmv0, hnv_f, hnv0, hnc_f]; rw [hcs.1, hmv0, hcs.2.1, hnv0] at hch
    refine ⟨hch.1, hch.2.1, fun l hl => ?_, fun l hl w hw => ?_,
      fun l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne' hdiv => ?_⟩
    · have ⟨h1, h2⟩ := hch.2.2.1 l hl
      rw [hge _ k_ge4224, hge _ k_ge4224]
      exact ⟨dk6_wchain_congr (fun _ _ => hge _ k_ge4224) h1, h2⟩
    · have hw0 := hch.2.2.2.1 l hl w hw
      rw [hsz_eq, hlit_eq, hlit_eq, hge _ k_ge4224]
      exact ⟨hw_lt w (dk6_wmem_flatten (hch.1.symm ▸ hl) hw), hw0.2.1, hw0.2.2.1, hw0.2.2.2⟩
    · rw [hlit_eq, hlit_eq]
      exact hch.2.2.2.2 l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne' hdiv
  have htr_ok : DefK6TrailOk sf := by
    dsimp only [DefK6TrailOk, DefK6TrailOkAt]
    have hlvl_f : sf[fkhLvl]?.getD 0#32 = 0#32 := by
      rw [hne fkhLvl (by decide) (by decide) (by decide) (by decide)]; exact hcs.2.2.1
    have hte_f : sf[fkhTrlEnd]?.getD 0#32 = 0#32 := by
      rw [hne fkhTrlEnd (by decide) (by decide) (by decide) (by decide)]; exact hcs.2.2.2.1
    rw [hmv_f, hmv0, hnv_f, hnv0, hnc_f, hlvl_f, hte_f]
    refine ⟨Nat.zero_le _, Nat.le_refl _, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_,
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun v hv _ => ?_, fun _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun hinc => ?_⟩
    · rw [hge _ k_ge4224, hcs.2.2.2.2.2.1 l hl]; exact Or.inl rfl
    · rw [hge _ k_ge4224, hge _ k_ge4224,
        hcs.2.2.2.2.2.1 l hl, hcs.2.2.2.2.2.1 (l ^^^ 1) (fa1_nat_xor1_lt hl)]
      exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
    · rw [hge _ k_ge4224, hcs.2.2.2.2.2.1 l hl]
      exact ⟨fun h => absurd rfl h, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
    · rw [hge _ (Nat.le_add_right _ _), hge _ k_ge4224]; exact hcs.2.2.2.2.1 v hv
    · rw [hne fkhIncons (by decide) (by decide) (by decide) (by decide)] at hinc ⊢
      have ⟨hlt, hsz0⟩ := hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hinc
      exact ⟨hlt, fun k hk => by rw [hsz_eq, hsz0] at hk; exact absurd hk (Nat.not_lt_zero _)⟩
  have hfl_ok : DefK6FlagsClean sf :=
    dk6_flagsClean_congr (by rw [hmv_f, hcs.1]) (by rw [hnv_f, hcs.2.1])
      (fun _ _ => by rw [hge _ k_ge4224]) hcs.2.2.2.2.2.2.1
  refine ⟨⟨hbuf_f, hcl_ok, hun_ok, hw_ok, htr_ok, hfl_ok⟩, fun c hc => ?_⟩
  rw [honc_f] at hc
  obtain ⟨c0, hc0, ha0, hs0, hl0⟩ := (hcs.2.2.2.2.2.2.2.2.2.2.1 c hc).2.2.2
  exact ⟨c0, by rw [honc0]; exact hc0, by rw [(hcl_eq c).2.2]; exact ha0,
    by rw [hsz_eq c]; exact hs0, fun k hk => ⟨k, by rw [hsz_eq c, hs0]; exact hk,
      by rw [hlit_eq c k]; exact hl0 k hk⟩⟩

/-- Preserving `DefK6Inv` and `DefK6OrigSubset` across swapping two entries in `o_units`. -/
public theorem dk6_inv_origSubset_of_unit_swap {scr0 scr : List (BitVec 32)} {mv ui rj : Nat}
    (hinv : DefK6Inv scr) (hsub : DefK6OrigSubset scr0 scr)
    (hmv : (scr[fkhMaxV]?.getD 0#32).toNat = mv)
    (hui : ui < (scr[fkhNunits]?.getD 0#32).toNat) (hrj : rj < (scr[fkhNunits]?.getD 0#32).toNat)
    (hi_u : 4224 + 41 * mv + ui < scr.length) (hi_j : 4224 + 41 * mv + rj < scr.length)
    (hbuf' : FidK6BufOk ((scr.set (4224 + 41 * mv + ui) (scr[4224 + 41 * mv + rj]'hi_j)).set
      (4224 + 41 * mv + rj) (scr[4224 + 41 * mv + ui]'hi_u))) :
    let scr' := (scr.set (4224 + 41 * mv + ui) (scr[4224 + 41 * mv + rj]'hi_j)).set
      (4224 + 41 * mv + rj) (scr[4224 + 41 * mv + ui]'hi_u)
    DefK6Inv scr' ∧ DefK6OrigSubset scr0 scr' := by
  intro scr'
  have hnu_le := hinv.2.2.1.1; rw [hmv] at hnu_le
  have hnv_le := hinv.2.1.1; rw [hmv] at hnv_le
  have hnc_le := hinv.1.2.2.2.2.1; rw [hmv] at hnc_le
  have hte_le := hinv.2.2.2.2.1.1
  have hui2 : ui < 2 * mv := Nat.lt_of_lt_of_le hui hnu_le
  have hrj2 : rj < 2 * mv := Nat.lt_of_lt_of_le hrj hnu_le
  have hne : ∀ j, j ≠ 4224 + 41 * mv + ui → j ≠ 4224 + 41 * mv + rj → scr'[j]? = scr[j]? :=
    fun _ h1 h2 => by
      dsimp only [scr']; rw [List.getElem?_set_ne h2.symm, List.getElem?_set_ne h1.symm]
  have hlo : ∀ {j}, j < 4224 + 41 * mv → scr'[j]? = scr[j]? := fun {j} hj =>
    hne j (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)))
  have hhi : ∀ {j}, 4224 + 45 * mv ≤ j → scr'[j]? = scr[j]? := fun {j} hj =>
    hne j (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base 41 2 45 hui2 rfl) hj))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base 41 2 45 hrj2 rfl) hj))
  have hhdr : ∀ j, decide (j < 4224) = true → scr'[j]? = scr[j]? := fun _ hj =>
    hlo (k_hdr_lt_base (of_decide_eq_true hj))
  have hmv' := hhdr fkhMaxV rfl; have hnv' := hhdr fkhNv rfl; have hnc' := hhdr fkhNc rfl
  exact dk6_inv_origSubset_of_pres hinv hsub hbuf' hmv hmv' hnv' hnc' (hhdr fkhOrigNc rfl)
    (hhdr fkhAlen rfl) (hhdr fkhLvl rfl) (hhdr fkhTrlEnd rfl) (hhdr fkhIncons rfl)
    (fun c hc => have hc4 := Nat.lt_of_lt_of_le hc hnc_le
      ⟨hlo (k_reg_lt_base 29 4 41 hc4 rfl), hlo (k_reg_lt_base 33 4 41 hc4 rfl),
        hlo (k_reg_lt_base 37 4 41 hc4 rfl)⟩)
    (fun _ _ => hhi (k_reg_ge_base 45 47 rfl))
    (fun u hu => have hu' := Nat.lt_of_lt_of_le hu hnv_le
      ⟨hlo (k_reg0_lt_base 41 hu' rfl), hlo (k_reg1_lt_base 41 hu' rfl)⟩)
    (fun i hi => hlo (k_reg_lt_base 5 1 41
      (k_mul1 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi hte_le) hnv_le)) rfl))
    (fun l hl => hlo (k_reg_lt_base 9 2 41 (n_mul_lt_mul hl hnv_le) rfl))
    (fun u hu => hlo (k_reg_lt_base 6 1 41 (k_mul1 (Nat.lt_of_lt_of_le hu hnv_le)) rfl))
    (fun hsz_eq => by
      dsimp only [DefK6UnitsOk]; rw [hmv', hnc', hhdr fkhNunits rfl]
      refine ⟨hinv.2.2.1.1, fun q hq => ?_⟩
      rw [hmv]
      have hq_ok : ∀ r < (scr[fkhNunits]?.getD 0#32).toNat,
          let c := (scr[4224 + 41 * mv + r]?.getD 0#32).toNat
          c < (scr[fkhNc]?.getD 0#32).toNat ∧ dk6Sz scr' c = 1 := fun r hr => by
        have ⟨h1, h2⟩ := hinv.2.2.1.2 r hr; rw [hmv] at h1 h2
        exact ⟨h1, by rw [hsz_eq _ h1]; exact h2⟩
      by_cases hqj : q = rj
      · subst hqj
        have hget : scr'[4224 + 41 * mv + q]? = some (scr[4224 + 41 * mv + ui]'hi_u) :=
          List.getElem?_set_self (by rw [List.length_set]; exact hi_j)
        rw [hget, Option.getD_some,
          ← Option.getD_some (a := scr[4224 + 41 * mv + ui]'hi_u) (b := 0#32),
          ← List.getElem?_eq_getElem hi_u]
        exact hq_ok ui hui
      · by_cases hqu : q = ui
        · subst hqu
          have hget : scr'[4224 + 41 * mv + q]? = some (scr[4224 + 41 * mv + rj]'hi_j) := by
            dsimp only [scr']
            rw [List.getElem?_set_ne (k_reg_same_ne (Ne.symm hqj)), List.getElem?_set_self hi_u]
          rw [hget, Option.getD_some,
            ← Option.getD_some (a := scr[4224 + 41 * mv + rj]'hi_j) (b := 0#32),
            ← List.getElem?_eq_getElem hi_j]
          exact hq_ok rj hrj
        · rw [hne _ (k_reg_same_ne hqu) (k_reg_same_ne hqj)]; exact hq_ok q hq)
    (dk6_watches_of_pres hinv hmv hmv' hnv' hnc'
      (fun l hl => ⟨hlo (k_reg_lt_base 11 2 41 (n_mul_lt_mul hl hnv_le) rfl),
        hhi (k_reg_ge_base 45 45 rfl)⟩)
      (fun w hw => have hw8 := n_2lt8 hw hnc_le
        ⟨hlo (k_reg_lt_base 13 8 41 hw8 rfl), hlo (k_reg_lt_base 21 8 41 hw8 rfl)⟩))

/-- Setting a mask/flag word at `idx < 4132` preserves `DefK6CoreUnsat` and `DefK6OrigSubset`. -/
public theorem dk6_coreUnsat_origSubset_of_set_lt4132 {scr0 scr : List (BitVec 32)}
    {idx : Nat} {v : BitVec 32} (hidx : idx < 4132)
    (hunsat : DefK6CoreUnsat scr) (hsub : DefK6OrigSubset scr0 scr) :
    DefK6CoreUnsat (scr.set idx v) ∧ DefK6OrigSubset scr0 (scr.set idx v) := by
  have hne : ∀ j, 4132 ≤ j → (scr.set idx v)[j]? = scr[j]? :=
    fun _ h => List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hidx h))
  have hge : ∀ {a b : Nat}, 4132 ≤ 4224 + a + b := Nat.le_trans (by decide) k_ge4224
  have hmv : (scr.set idx v)[fkhMaxV]? = scr[fkhMaxV]? := hne fkhMaxV (by decide)
  have honc : (scr.set idx v)[fkhOrigNc]? = scr[fkhOrigNc]? := hne fkhOrigNc (by decide)
  have hcl : ∀ c, dk6Off (scr.set idx v) c = dk6Off scr c ∧
      dk6Meta (scr.set idx v) c = dk6Meta scr c ∧
      dk6Aux (scr.set idx v) c = dk6Aux scr c := fun c => by
    dsimp only [dk6Off, dk6Meta, dk6Aux]
    rw [hmv, hne _ hge, hne _ hge, hne _ hge]; exact ⟨rfl, rfl, rfl⟩
  have hsz : ∀ c, dk6Sz (scr.set idx v) c = dk6Sz scr c :=
    fun c => by dsimp only [dk6Sz]; rw [(hcl c).2.1]
  have hlit : ∀ c k, dk6Lit (scr.set idx v) c k = dk6Lit scr c k := fun c k => by
    dsimp only [dk6Lit]; rw [hmv, (hcl c).1, hne _ (Nat.le_trans hge (Nat.le_add_right _ _))]
  have hcore : ∀ c, dk6IsCore (scr.set idx v) c ↔ dk6IsCore scr c :=
    fun c => by dsimp only [dk6IsCore]; rw [(hcl c).2.1]
  refine ⟨fun β hβ => hunsat β fun c hc hco => ?_, fun c hc => ?_⟩
  · have h1 := hβ c (by rw [honc]; exact hc) ((hcore c).mpr hco)
    dsimp only [dk6Sat] at h1 ⊢; rw [hsz c] at h1
    rcases h1 with ⟨k, hk, hsat⟩
    exact ⟨k, hk, by rw [← hlit c k]; exact hsat⟩
  · rw [honc] at hc
    obtain ⟨c0, hc0, ha0, hs0, hl0⟩ := hsub c hc
    refine ⟨c0, hc0, by rw [(hcl c).2.2]; exact ha0, by rw [hsz c]; exact hs0, fun k hk => ?_⟩
    obtain ⟨k', hk', heq⟩ := hl0 k hk
    exact ⟨k', by rw [hsz c]; exact hk', by rw [hlit c k']; exact heq⟩

/-- Setting bit `idx & 31` into a mask word `scr[widx]` makes `scr'[widx] ≠ 0#32` and preserves
any already-nonzero mask words. -/
public theorem dk6_mask_or_bit_ne0 (old eid : BitVec 32) :
    (old ||| (1#32 <<< ((eid &&& 2047#32) &&& 31#32))) ≠ 0#32 := by
  intro h
  have hbit := congrArg (fun x : BitVec 32 => x.getLsbD (((eid &&& 2047#32) &&& 31#32).toNat)) h
  have hlt : ((eid &&& 2047#32) &&& 31#32).toNat < 32 := by
    rw [BitVec.toNat_and, show (31#32 : BitVec 32).toNat = 2 ^ 5 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft] at hbit
  exact Nat.not_lt.mpr hbit.2 (by simpa [BitVec.toNat_and] using hlt)

private theorem compactSem_of_pres {scr0 scr_pre scr scr' : List (BitVec 32)}
    {mv nv onc nc dst_off nunits nunits' cid : Nat}
    (hmv0 : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hcs : CompactSem scr0 scr_pre scr mv nv onc nc dst_off nunits cid)
    (hmv : scr'[fkhMaxV]? = scr[fkhMaxV]?) (hnv : scr'[fkhNv]? = scr[fkhNv]?)
    (hlvl : scr'[fkhLvl]? = scr[fkhLvl]?) (hte : scr'[fkhTrlEnd]? = scr[fkhTrlEnd]?)
    (hlr : ∀ v < nv, scr'[4224 + v]? = scr[4224 + v]? ∧
      scr'[4224 + mv + v]? = scr[4224 + mv + v]?)
    (hval : ∀ l < 2 * nv, scr'[4224 + 9 * mv + l]? = scr[4224 + 9 * mv + l]?)
    (hfl : ∀ v < (scr[fkhNv]?.getD 0#32).toNat,
      scr'[4224 + 6 * mv + v]? = scr[4224 + 6 * mv + v]?)
    (har : ∀ k < (scr_pre[fkhAlen]?.getD 0#32).toNat,
      scr'[4224 + 47 * mv + k]? = scr[4224 + 47 * mv + k]?)
    (hcl : ∀ c < nc,
      scr'[4224 + 29 * mv + c]? = scr[4224 + 29 * mv + c]? ∧
      scr'[4224 + 33 * mv + c]? = scr[4224 + 33 * mv + c]? ∧
      scr'[4224 + 37 * mv + c]? = scr[4224 + 37 * mv + c]?)
    (hun' : (∀ c < nc, dk6Sz scr' c = dk6Sz scr c) →
      ∀ u < nunits', let c := (scr'[4224 + 41 * mv + u]?.getD 0#32).toNat
      c < nc ∧ dk6Sz scr' c = 1)
    (hinc' : (∀ c < nc, dk6Sz scr' c = dk6Sz scr c) →
      let inc := scr'[fkhIncons]?.getD 0xFFFFFFFF#32
      inc ≠ 0xFFFFFFFF#32 → inc.toNat < nc ∧ dk6Sz scr' inc.toNat = 0)
    (hw' : (∀ c < nc, dk6Sz scr' c = dk6Sz scr c) →
      (∀ c < nc, ∀ k < dk6Sz scr c, dk6Lit scr' c k = dk6Lit scr c k) →
      ∃ chains, DefK6WatchesOkWith scr' chains ∧ ∀ w ∈ chains.flatten, w < 2 * nc) :
    CompactSem scr0 scr_pre scr' mv nv onc nc dst_off nunits' cid := by
  have hmv_s : (scr[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hcs.1, hmv0]
  have hcl_eq : ∀ c < nc, dk6Off scr' c = dk6Off scr c ∧ dk6Meta scr' c = dk6Meta scr c ∧
      dk6Aux scr' c = dk6Aux scr c := fun c hc => by
    dsimp only [dk6Off, dk6Meta, dk6Aux]
    rw [hmv, hmv_s, (hcl c hc).1, (hcl c hc).2.1, (hcl c hc).2.2]; exact ⟨rfl, rfl, rfl⟩
  have hsz_eq : ∀ c < nc, dk6Sz scr' c = dk6Sz scr c :=
    fun c hc => by dsimp only [dk6Sz]; rw [(hcl_eq c hc).2.1]
  have hlit_eq : ∀ c < nc, ∀ k < dk6Sz scr c, dk6Lit scr' c k = dk6Lit scr c k :=
    fun c hc k hk => by
      have hce := (hcs.2.2.2.2.2.2.2.2.2.2.1 c hc).1
      have hdst_al := hcs.2.2.2.2.2.2.2.2.1
      dsimp only [dk6Lit]
      rw [hmv, hmv_s, (hcl_eq c hc).1, Nat.add_assoc,
        har _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.le_trans hce hdst_al)),
        ← Nat.add_assoc]
  refine ⟨hmv.trans hcs.1, hnv.trans hcs.2.1,
    by rw [hlvl]; exact hcs.2.2.1, by rw [hte]; exact hcs.2.2.2.1,
    fun v hv => by rw [(hlr v hv).1, (hlr v hv).2]; exact hcs.2.2.2.2.1 v hv,
    fun l hl => by rw [hval l hl]; exact hcs.2.2.2.2.2.1 l hl,
    dk6_flagsClean_congr hmv hnv (fun v hv => by rw [hmv_s, hfl v hv]) hcs.2.2.2.2.2.2.1,
    hcs.2.2.2.2.2.2.2.1, hcs.2.2.2.2.2.2.2.2.1,
    fun k hk1 hk2 => by rw [har k hk2]; exact hcs.2.2.2.2.2.2.2.2.2.1 k hk1 hk2,
    fun c hc => by
      have ho := hcs.2.2.2.2.2.2.2.2.2.2.1 c hc
      refine ⟨by rw [(hcl_eq c hc).1, hsz_eq c hc]; exact ho.1,
        by dsimp only [dk6IsLrn]; rw [(hcl_eq c hc).2.1]; exact ho.2.1,
        fun k hk => by rw [hsz_eq c hc] at hk; rw [hlit_eq c hc k hk]; exact ho.2.2.1 k hk, ?_⟩
      obtain ⟨c0, hc0, ha0, hs0, hl0⟩ := ho.2.2.2
      exact ⟨c0, hc0, by rw [(hcl_eq c hc).2.2]; exact ha0, by rw [hsz_eq c hc]; exact hs0,
        fun k hk => by rw [hlit_eq c hc k (by rw [hs0]; exact hk)]; exact hl0 k hk⟩,
    fun c1 c2 h12 h2 => by
      have h1 := Nat.lt_trans h12 h2
      rw [(hcl_eq c1 h1).1, hsz_eq c1 h1, (hcl_eq c2 h2).1]
      exact hcs.2.2.2.2.2.2.2.2.2.2.2.1 c1 c2 h12 h2,
    hun' hsz_eq, hinc' hsz_eq, hw' hsz_eq hlit_eq⟩

/-- Setting `fkhIncons = new_nc` when `dk6Sz scr new_nc = 0` upgrades `CompactSem`. -/
public theorem compactSem_set_incons {scr0 scr_pre scr : List (BitVec 32)}
    {mv nv onc new_nc dst_off nunits cid : Nat} {new_nc_v : BitVec 32}
    (hmin : 4224 ≤ scr.length) (hmv0 : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hcs : CompactSem scr0 scr_pre scr mv nv onc (new_nc + 1) dst_off nunits (cid + 1))
    (hncv : new_nc_v.toNat = new_nc) (hsz0 : dk6Sz scr new_nc = 0) :
    CompactSem scr0 scr_pre (scr.set 4199 new_nc_v)
      mv nv onc (new_nc + 1) dst_off nunits (cid + 1) := by
  have hne : ∀ j, j ≠ 4199 → (scr.set 4199 new_nc_v)[j]? = scr[j]? :=
    fun _ h => List.getElem?_set_ne h.symm
  have hge : ∀ j, 4224 ≤ j → (scr.set 4199 new_nc_v)[j]? = scr[j]? :=
    fun _ hj => hne _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hj))
  have hmv := hne fkhMaxV (by decide)
  have hnv := hne fkhNv (by decide)
  exact compactSem_of_pres hmv0 hcs hmv hnv (hne fkhLvl (by decide)) (hne fkhTrlEnd (by decide))
    (fun _ _ => ⟨hge _ (Nat.le_add_right _ _), hge _ k_ge4224⟩)
    (fun _ _ => hge _ k_ge4224) (fun _ _ => hge _ k_ge4224) (fun _ _ => hge _ k_ge4224)
    (fun _ _ => ⟨hge _ k_ge4224, hge _ k_ge4224, hge _ k_ge4224⟩)
    (fun hsz u hu => by
      dsimp only; rw [hge _ k_ge4224]
      have ⟨hlt, hs1⟩ := hcs.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu
      exact ⟨hlt, by rw [hsz _ hlt]; exact hs1⟩)
    (fun hsz _ => by
      unfold fkhIncons
      rw [List.getElem?_set_self (Nat.lt_of_lt_of_le (by decide) hmin), Option.getD_some, hncv]
      exact ⟨Nat.lt_succ_self _, by rw [hsz _ (Nat.lt_succ_self _)]; exact hsz0⟩)
    (compactSem_watches_of_pres hmv0 hcs hmv hnv (hne fkhNc (by decide))
      (fun _ _ => ⟨hge _ k_ge4224, hge _ k_ge4224⟩)
      (fun _ _ => ⟨hge _ k_ge4224, hge _ k_ge4224⟩))

/-- Pushing `new_nc` into `o_units[nunits]` when `dk6Sz scr new_nc = 1` upgrades `CompactSem`. -/
public theorem compactSem_set_unit {scr0 scr_pre scr : List (BitVec 32)}
    {mv nv onc new_nc dst_off nunits cid : Nat} {new_nc_v : BitVec 32}
    (hmv_lo : 256 ≤ mv) (hnv_le : nv ≤ mv)
    (hmv0 : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnv0 : (scr0[fkhNv]?.getD 0#32).toNat = nv)
    (hnc_4 : (scr[fkhNc]?.getD 0#32).toNat ≤ 4 * mv)
    (hnew_lt : new_nc < 4 * mv) (hnu_4 : nunits < 4 * mv)
    (hi_u : 4224 + 41 * mv + nunits < scr.length)
    (hcs : CompactSem scr0 scr_pre scr mv nv onc (new_nc + 1) dst_off nunits (cid + 1))
    (hncv : new_nc_v.toNat = new_nc) (hsz1 : dk6Sz scr new_nc = 1) :
    CompactSem scr0 scr_pre (scr.set (4224 + 41 * mv + nunits) new_nc_v)
      mv nv onc (new_nc + 1) dst_off (nunits + 1) (cid + 1) := by
  have _ := hmv_lo; have _ := hnc_4
  have hnv_s : (scr[fkhNv]?.getD 0#32).toNat = nv := by rw [hcs.2.1, hnv0]
  have hne : ∀ j, j ≠ 4224 + 41 * mv + nunits →
      (scr.set (4224 + 41 * mv + nunits) new_nc_v)[j]? = scr[j]? :=
    fun _ h => List.getElem?_set_ne h.symm
  have hlo : ∀ {j}, j < 4224 + 41 * mv →
      (scr.set (4224 + 41 * mv + nunits) new_nc_v)[j]? = scr[j]? := fun {j} hj =>
    hne j (Nat.ne_of_lt (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)))
  have hhi : ∀ {j}, 4224 + 45 * mv ≤ j →
      (scr.set (4224 + 41 * mv + nunits) new_nc_v)[j]? = scr[j]? := fun {j} hj =>
    hne j (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base 41 4 45 hnu_4 rfl) hj))
  have hhdr : ∀ j, decide (j < 4224) = true →
      (scr.set (4224 + 41 * mv + nunits) new_nc_v)[j]? = scr[j]? := fun _ hj =>
    hlo (k_hdr_lt_base (of_decide_eq_true hj))
  have hmv := hhdr fkhMaxV rfl
  have hnv := hhdr fkhNv rfl
  exact compactSem_of_pres hmv0 hcs hmv hnv (hhdr fkhLvl rfl) (hhdr fkhTrlEnd rfl)
    (fun v hv => have hv' := Nat.lt_of_lt_of_le hv hnv_le
      ⟨hlo (k_reg0_lt_base 41 hv' rfl), hlo (k_reg1_lt_base 41 hv' rfl)⟩)
    (fun l hl => hlo (k_reg_lt_base 9 2 41 (n_mul_lt_mul hl hnv_le) rfl))
    (fun v hv => by
      rw [hnv_s] at hv
      exact hlo (k_reg_lt_base 6 1 41 (k_mul1 (Nat.lt_of_lt_of_le hv hnv_le)) rfl))
    (fun _ _ => hhi (k_reg_ge_base 45 47 rfl))
    (fun c hc => have hc4 := Nat.lt_of_lt_of_le hc hnew_lt
      ⟨hlo (k_reg_lt_base 29 4 41 hc4 rfl), hlo (k_reg_lt_base 33 4 41 hc4 rfl),
        hlo (k_reg_lt_base 37 4 41 hc4 rfl)⟩)
    (fun hsz u hu => by
      by_cases hu_eq : u = nunits
      · subst hu_eq
        rw [List.getElem?_set_self hi_u, Option.getD_some, hncv]
        exact ⟨Nat.lt_succ_self _, by rw [hsz _ (Nat.lt_succ_self _)]; exact hsz1⟩
      · rw [hne _ (k_reg_same_ne hu_eq)]
        have ⟨hlt, hs1⟩ := hcs.2.2.2.2.2.2.2.2.2.2.2.2.1 u (n_lt_of_lt_succ_ne hu hu_eq)
        exact ⟨hlt, by rw [hsz _ hlt]; exact hs1⟩)
    (fun hsz hinc => by
      rw [hhdr fkhIncons rfl] at hinc ⊢
      have ⟨hlt, hs0⟩ := hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hinc
      exact ⟨hlt, by rw [hsz _ hlt]; exact hs0⟩)
    (compactSem_watches_of_pres hmv0 hcs hmv hnv (hhdr fkhNc rfl)
      (fun l hl => by
        rw [hnv_s] at hl
        exact ⟨hlo (k_reg_lt_base 11 2 41 (n_mul_lt_mul hl hnv_le) rfl),
          hhi (k_reg_ge_base 45 45 rfl)⟩)
      (fun w hw => have hw8 := n_2lt8 hw hnew_lt
        ⟨hlo (k_reg_lt_base 13 8 41 hw8 rfl), hlo (k_reg_lt_base 21 8 41 hw8 rfl)⟩))

/-- Upgrading `CompactSem` across `kissat_def_kitten_watch(h, new_nc, l0, l1, sz)`. -/
public theorem compactSem_of_watch {scr0 scr_pre scr scr' : List (BitVec 32)}
    {mv nv onc new_nc dst_off nunits cid : Nat} {new_nc_v l0 l1 sz : BitVec 32}
    (hmv_lo : 256 ≤ mv) (hnv_le : nv ≤ mv)
    (hmv0 : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnv0 : (scr0[fkhNv]?.getD 0#32).toNat = nv)
    (hfit : 4224 + 47 * mv + (scr_pre[fkhAlen]?.getD 0#32).toNat ≤ scr.length)
    (hnc_lt : new_nc < (scr[fkhNc]?.getD 0#32).toNat) (hnc_4 : new_nc < 4 * mv)
    (hnu_4 : nunits ≤ 4 * mv)
    (hncv : new_nc_v.toNat = new_nc)
    (hsz_ge2 : 2 ≤ sz.toNat) (hsz_eq : sz.toNat = dk6Sz scr new_nc)
    (hl0_lt : l0.toNat < 2 * nv) (hl1_lt : l1.toNat < 2 * nv)
    (hl0_eq : l0.toNat = dk6Lit scr new_nc 0) (hl1_eq : l1.toNat = dk6Lit scr new_nc 1)
    (hcs : CompactSem scr0 scr_pre scr mv nv onc (new_nc + 1) dst_off nunits (cid + 1))
    (hw_ex : ∃ chains, DefK6WatchesOkWith scr chains ∧ ∀ w ∈ chains.flatten, w < 2 * new_nc)
    (hpres : ∀ idx < scr.length, (idx < 4224 + 11 * mv ∨
      (4224 + 29 * mv ≤ idx ∧ idx < 4224 + 45 * mv) ∨ 4224 + 47 * mv ≤ idx) →
      scr'[idx]? = scr[idx]?)
    (hwpost : DefK6WatchPost scr new_nc_v l0 l1 sz scr') :
    CompactSem scr0 scr_pre scr' mv nv onc (new_nc + 1) dst_off nunits (cid + 1) := by
  have _ := hmv_lo
  have hmv_s : (scr[fkhMaxV]?.getD 0#32).toNat = mv := by rw [hcs.1, hmv0]
  have hnv_s : (scr[fkhNv]?.getD 0#32).toNat = nv := by rw [hcs.2.1, hnv0]
  have hlo : ∀ idx < 4224 + 11 * mv, scr'[idx]? = scr[idx]? := fun idx hi =>
    hpres idx (Nat.lt_of_lt_of_le hi (Nat.le_trans (k_reg_ge_base 11 47 rfl) hfit)) (Or.inl hi)
  have hmid : ∀ idx, 4224 + 29 * mv ≤ idx → idx < 4224 + 45 * mv → scr'[idx]? = scr[idx]? :=
    fun idx h1 h2 =>
      hpres idx (Nat.lt_of_lt_of_le h2 (Nat.le_trans (k_reg_ge_base 45 47 rfl) hfit))
        (Or.inr (Or.inl ⟨h1, h2⟩))
  have har : ∀ k < (scr_pre[fkhAlen]?.getD 0#32).toNat,
      scr'[4224 + 47 * mv + k]? = scr[4224 + 47 * mv + k]? :=
    fun k hk => hpres _ (k_ar_lt_len hk hfit) (Or.inr (Or.inr (Nat.le_add_right _ _)))
  have hhdr : ∀ j, decide (j < 4224) = true → scr'[j]? = scr[j]? := fun _ hj =>
    hlo _ (k_hdr_lt_base (of_decide_eq_true hj))
  refine compactSem_of_pres hmv0 hcs (hhdr fkhMaxV rfl) (hhdr fkhNv rfl)
    (hhdr fkhLvl rfl) (hhdr fkhTrlEnd rfl)
    (fun v hv => have hv' := Nat.lt_of_lt_of_le hv hnv_le
      ⟨hlo _ (k_reg0_lt_base 11 hv' rfl), hlo _ (k_reg1_lt_base 11 hv' rfl)⟩)
    (fun l hl => hlo _ (k_reg_lt_base 9 2 11 (n_mul_lt_mul hl hnv_le) rfl))
    (fun v hv => by
      rw [hnv_s] at hv
      exact hlo _ (k_reg_lt_base 6 1 11 (k_mul1 (Nat.lt_of_lt_of_le hv hnv_le)) rfl))
    har
    (fun c hc => have hc4 := Nat.lt_of_lt_of_le hc hnc_4
      ⟨hmid _ (k_reg_ge_base 29 29 rfl) (k_reg_lt_base 29 4 45 hc4 rfl),
       hmid _ (k_reg_ge_base 29 33 rfl) (k_reg_lt_base 33 4 45 hc4 rfl),
       hmid _ (k_reg_ge_base 29 37 rfl) (k_reg_lt_base 37 4 45 hc4 rfl)⟩)
    (fun hsz u hu => by
      rw [hmid (4224 + 41 * mv + u) (k_reg_ge_base 29 41 rfl)
        (k_reg_lt_base 41 4 45 (Nat.lt_of_lt_of_le hu hnu_4) rfl)]
      have ⟨hlt, hs1⟩ := hcs.2.2.2.2.2.2.2.2.2.2.2.2.1 u hu
      exact ⟨hlt, by rw [hsz _ hlt]; exact hs1⟩)
    (fun hsz hinc => by
      rw [hhdr fkhIncons rfl] at hinc ⊢
      have ⟨hlt, hs0⟩ := hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hinc
      exact ⟨hlt, by rw [hsz _ hlt]; exact hs0⟩)
    (fun _ _ => ?_)
  obtain ⟨chs, hch, hw_lt⟩ := hw_ex
  have hne0 : 2 * new_nc_v.toNat ∉ chs.flatten := fun hm =>
    Nat.lt_irrefl _ (hncv ▸ hw_lt _ hm)
  have hne1 : 2 * new_nc_v.toNat + 1 ∉ chs.flatten := fun hm =>
    Nat.not_lt.mpr (Nat.le_succ _) (hncv ▸ hw_lt _ hm)
  refine ⟨dk6WatchChains chs l0.toNat l1.toNat new_nc_v.toNat,
    hwpost chs hch (by rw [hnv_s, hmv_s]; exact hnv_le) (by rw [hncv]; exact hnc_lt)
      (by rw [hnv_s]; exact hl0_lt) (by rw [hnv_s]; exact hl1_lt)
      (by rw [hncv, ← hsz_eq]; exact hsz_ge2) (by rw [hncv]; exact hsz_eq)
      (by rw [hncv]; exact hl0_eq) (by rw [hncv]; exact hl1_eq) hne0 hne1, ?_⟩
  intro w hw
  dsimp only [dk6WatchChains] at hw
  have hmem_push : ∀ (xs : List (List Nat)) (i a x : Nat),
      x ∈ (xs.set i (xs[i]?.getD [] ++ [a])).flatten → x ∈ xs.flatten ∨ x = a := by
    intro xs i a x hx
    rcases List.mem_flatten.mp hx with ⟨l, hl, hxl⟩
    rcases List.mem_iff_getElem.mp hl with ⟨idx, hidx, rfl⟩
    by_cases hEq : idx = i
    · subst hEq; rw [List.getElem_set_self] at hxl
      rcases List.mem_append.mp hxl with h1 | h2
      · by_cases hlt : idx < xs.length
        · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at h1
          exact Or.inl (List.mem_flatten.mpr ⟨xs[idx]'hlt, List.getElem_mem _, h1⟩)
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h1; cases h1
      · exact Or.inr (by simpa using h2)
    · rw [List.getElem_set_ne (Ne.symm hEq)] at hxl
      exact Or.inl (List.mem_flatten.mpr ⟨xs[idx]'(by simpa using hidx), List.getElem_mem _, hxl⟩)
  rcases hmem_push _ _ _ w hw with h1 | rfl
  · rcases hmem_push _ _ _ w h1 with h2 | rfl
    · exact Nat.lt_trans (hw_lt w h2) (n_2k_lt_2succ _)
    · rw [hncv]; exact n_2k_lt_2succ _
  · rw [hncv]; exact n_2k1_lt_2succ _

/-- Helper: building `DefK6WChain` from a linked list of distinct watches `ws` in `scr`. -/
private theorem dk6_wchain_of_linked {scr : List (BitVec 32)} {mv : Nat} :
    ∀ (ws : List Nat) (head : BitVec 32),
      (match ws with | [] => head = 0xFFFFFFFF#32 | w :: _ => head = BitVec.ofNat 32 w) →
      (∀ w ∈ ws, w < 8 * mv) →
      (∀ i (hi : i + 1 < ws.length),
        scr[4224 + 13 * mv + ws[i]'(Nat.lt_of_succ_lt hi)]?.getD 0xFFFFFFFF#32 =
          BitVec.ofNat 32 (ws[i + 1]'hi)) →
      (∀ w, ws.getLast? = some w → scr[4224 + 13 * mv + w]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) →
      DefK6WChain scr mv head ws := by
  intro ws
  induction ws with
  | nil => intro head hh _ _ _; subst hh; exact .nil
  | cons w rest ih =>
    intro head hh hlt hlink hlast; dsimp only at hh; subst hh
    refine .cons (hlt w (List.mem_cons_self ..)) ?_
    cases rest with
    | nil => rw [hlast w rfl]; exact .nil
    | cons w2 rest2 =>
      have h0 := hlink 0 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
      rw [h0]
      exact ih (BitVec.ofNat 32 w2) rfl (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
        (fun i hi => by
          simpa only [List.getElem_cons_succ] using hlink (i + 1) (Nat.succ_lt_succ hi))
        (fun x hx => hlast x (by simpa only [List.getLast?_cons_cons] using hx))

/-- Helper: replacing `chains[lit]` with a duplicate-free subset `ws ⊆ chains[lit]` preserves
`chains.flatten.Nodup`. -/
private theorem dk6_chains_set_subset_nodup :
    ∀ {chains : List (List Nat)} {lit : Nat} {ws : List Nat},
      chains.flatten.Nodup → (hlit : lit < chains.length) → ws.Nodup →
      (∀ w ∈ ws, w ∈ chains[lit]'hlit) → (chains.set lit ws).flatten.Nodup := by
  intro xs
  induction xs with
  | nil => intro _ _ _ hk; cases hk
  | cons a rest ih =>
    intro k ys hnd' hk hys_nd hys_sub
    rw [List.flatten_cons, List.nodup_append] at hnd'
    cases k with
    | zero =>
      simp only [List.set_cons_zero, List.flatten_cons, List.nodup_append]
      exact ⟨hys_nd, hnd'.2.1, fun x hx y hy => hnd'.2.2 x (hys_sub x hx) y hy⟩
    | succ k' =>
      simp only [List.set_cons_succ, List.flatten_cons, List.nodup_append]
      refine ⟨hnd'.1, ih hnd'.2.1 (by simpa using hk) hys_nd (by simpa using hys_sub),
        fun x hx y hy heq => ?_⟩
      subst heq
      rcases List.mem_flatten.mp hy with ⟨l, hl, hxl⟩
      rcases List.mem_iff_getElem.mp hl with ⟨idx, hidx, rfl⟩
      by_cases hEq : idx = k'
      · subst hEq; rw [List.getElem_set_self] at hxl
        exact hnd'.2.2 x hx x (List.mem_flatten.mpr
          ⟨rest[idx]'(by simpa using hk), List.getElem_mem _, hys_sub x hxl⟩) rfl
      · rw [List.getElem_set_ne (Ne.symm hEq)] at hxl
        exact hnd'.2.2 x hx x (List.mem_flatten.mpr
          ⟨rest[idx]'(by simpa using hidx), List.getElem_mem _, hxl⟩) rfl

private theorem list_flatten_nodup_disj : ∀ (xs : List (List Nat)), xs.flatten.Nodup →
    ∀ i j (hi : i < xs.length) (hj : j < xs.length), i ≠ j → ∀ x ∈ xs[i], x ∉ xs[j] := by
  intro xs
  induction xs with
  | nil => intro _ _ _ hi; cases hi
  | cons _ rest ih =>
    intro hnd0 i j hi hj hij x hx1 hx2
    rw [List.flatten_cons, List.nodup_append] at hnd0
    cases i with
    | zero =>
      cases j with
      | zero => exact hij rfl
      | succ j' =>
        exact hnd0.2.2 x (by simpa using hx1) x (List.mem_flatten.mpr
          ⟨rest[j']'(by simpa using hj), List.getElem_mem _, by simpa using hx2⟩) rfl
    | succ i' =>
      cases j with
      | zero =>
        exact hnd0.2.2 x (by simpa using hx2) x (List.mem_flatten.mpr
          ⟨rest[i']'(by simpa using hi), List.getElem_mem _, by simpa using hx1⟩) rfl
      | succ j' =>
        exact ih hnd0.2.1 i' j' (by simpa using hi) (by simpa using hj)
          (fun h => hij (congrArg Nat.succ h)) x (by simpa using hx1) (by simpa using hx2)

/-- Preserving `DefK6Inv` and `DefK6OrigSubset` after relinking literal `lit`'s watch chain
to a duplicate-free subset `ws ⊆ chains[lit]`. -/
public theorem dk6_inv_origSubset_of_wshuffle_relink {scr0 scr_in scr' : List (BitVec 32)}
    {chains : List (List Nat)} {ws : List Nat} {mv lit : Nat}
    (hinv : DefK6Inv scr_in) (hsub : DefK6OrigSubset scr0 scr_in)
    (hbuf' : FidK6BufOk scr')
    (hmv : (scr_in[fkhMaxV]?.getD 0#32).toNat = mv)
    (hlit : lit < 2 * (scr_in[fkhNv]?.getD 0#32).toNat)
    (hch : DefK6WatchesOkWith scr_in chains)
    (hws_nd : ws.Nodup) (hws_sub : ∀ w ∈ ws, w ∈ chains[lit]?.getD [])
    (hpres : ∀ idx,
      idx ≠ 4224 + 11 * mv + lit → idx ≠ 4224 + 45 * mv + lit →
      (∀ w ∈ ws, idx ≠ 4224 + 13 * mv + w) →
      scr'[idx]? = scr_in[idx]?)
    (hhead : scr'[4224 + 11 * mv + lit]?.getD 0xFFFFFFFF#32 =
      match ws with | [] => 0xFFFFFFFF#32 | w :: _ => BitVec.ofNat 32 w)
    (hlink : ∀ i (hi : i + 1 < ws.length),
      scr'[4224 + 13 * mv + ws[i]'(by omega)]?.getD 0xFFFFFFFF#32 =
        BitVec.ofNat 32 (ws[i + 1]'hi))
    (hlast : ∀ w, ws.getLast? = some w →
      scr'[4224 + 13 * mv + w]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (htail : scr'[4224 + 45 * mv + lit]?.getD 0xFFFFFFFF#32 =
      match ws.getLast? with | none => 0xFFFFFFFF#32 | some w => BitVec.ofNat 32 w) :
    DefK6Inv scr' ∧ DefK6OrigSubset scr0 scr' := by
  have hnv_le := hinv.2.1.1; rw [hmv] at hnv_le
  have hnc_le := hinv.1.2.2.2.2.1; rw [hmv] at hnc_le
  have hnu_le := hinv.2.2.1.1; rw [hmv] at hnu_le
  have hte_le := hinv.2.2.2.2.1.1
  have hlit2 : lit < 2 * mv := n_mul_lt_mul hlit hnv_le
  have hws_lt : ∀ w ∈ ws, w < 8 * mv := fun w hw =>
    n_2lt8 (hch.2.2.2.1 lit hlit w (hws_sub w hw)).1 hnc_le
  have hlo : ∀ {idx}, idx < 4224 + 11 * mv → scr'[idx]? = scr_in[idx]? := fun {idx} hi =>
    hpres idx (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (k_reg_ge_base 11 45 rfl)))
      (fun _ _ => Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (k_reg_ge_base 11 13 rfl)))
  have hhi : ∀ {idx}, 4224 + 21 * mv ≤ idx → idx ≠ 4224 + 45 * mv + lit →
      scr'[idx]? = scr_in[idx]? := fun {idx} h1 h2 =>
    hpres idx (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base 11 2 21 hlit2 rfl) h1)) h2
      (fun w hw => Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base 13 8 21 (hws_lt w hw) rfl) h1))
  have hhdr : ∀ j, decide (j < 4224) = true → scr'[j]? = scr_in[j]? := fun _ hj =>
    hlo (k_hdr_lt_base (of_decide_eq_true hj))
  have hmv' := hhdr fkhMaxV rfl; have hnv' := hhdr fkhNv rfl; have hnc' := hhdr fkhNc rfl
  have hlit_ch : lit < chains.length := by rw [hch.1]; exact hlit
  have hws_sub' : ∀ w ∈ ws, w ∈ chains[lit]'hlit_ch := fun w hw => by
    have := hws_sub w hw; rwa [List.getElem?_eq_getElem hlit_ch, Option.getD_some] at this
  have hnd' : (chains.set lit ws).flatten.Nodup :=
    dk6_chains_set_subset_nodup hch.2.1 hlit_ch hws_nd hws_sub'
  exact dk6_inv_origSubset_of_pres hinv hsub hbuf' hmv hmv' hnv' hnc' (hhdr fkhOrigNc rfl)
    (hhdr fkhAlen rfl) (hhdr fkhLvl rfl) (hhdr fkhTrlEnd rfl) (hhdr fkhIncons rfl)
    (fun c hc => have hc4 := Nat.lt_of_lt_of_le hc hnc_le
      ⟨hhi (k_reg_ge_base 21 29 rfl) (k_reg_ne_lo 29 4 45 hc4 rfl),
        hhi (k_reg_ge_base 21 33 rfl) (k_reg_ne_lo 33 4 45 hc4 rfl),
        hhi (k_reg_ge_base 21 37 rfl) (k_reg_ne_lo 37 4 45 hc4 rfl)⟩)
    (fun _ _ => hhi (k_reg_ge_base 21 47 rfl) (k_reg_ne_hi 45 2 47 hlit2 rfl))
    (fun u hu => have hu' := Nat.lt_of_lt_of_le hu hnv_le
      ⟨hlo (k_reg0_lt_base 11 hu' rfl), hlo (k_reg1_lt_base 11 hu' rfl)⟩)
    (fun i hi => hlo (k_reg_lt_base 5 1 11
      (k_mul1 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi hte_le) hnv_le)) rfl))
    (fun l hl => hlo (k_reg_lt_base 9 2 11 (n_mul_lt_mul hl hnv_le) rfl))
    (fun u hu => hlo (k_reg_lt_base 6 1 11 (k_mul1 (Nat.lt_of_lt_of_le hu hnv_le)) rfl))
    (fun _ => dk6_units_of_pres hinv hmv hmv' hnc' (hhdr fkhNunits rfl)
      (fun u hu => hhi (k_reg_ge_base 21 41 rfl)
        (k_reg_ne_lo 41 2 45 (Nat.lt_of_lt_of_le hu hnu_le) rfl))
      (fun c hc => hhi (k_reg_ge_base 21 33 rfl)
        (k_reg_ne_lo 33 4 45 (Nat.lt_of_lt_of_le hc hnc_le) rfl)))
    (fun hsz_eq hlit_eq => by
      refine ⟨chains.set lit ws, ?_⟩
      dsimp only [DefK6WatchesOkWith] at hch ⊢
      rw [hmv', hnv', hnc', hmv]; rw [hmv] at hch
      have hmem_old : ∀ l (hl : l < 2 * (scr_in[fkhNv]?.getD 0#32).toNat) w,
          w ∈ (chains.set lit ws)[l]?.getD [] → w ∈ chains[l]?.getD [] := fun l hl w hw => by
        by_cases hEq : l = lit
        · subst hEq
          rw [List.getElem?_set_self (by rw [hch.1]; exact hl), Option.getD_some] at hw
          exact hws_sub w hw
        · rw [List.getElem?_set_ne (Ne.symm hEq)] at hw; exact hw
      refine ⟨by rw [List.length_set, hch.1], hnd', fun l hl => ?_, fun l hl w hw => ?_,
        fun l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne hdiv => ?_⟩
      · by_cases hEq : l = lit
        · subst hEq
          rw [List.getElem?_set_self (by rw [hch.1]; exact hl), Option.getD_some]
          refine ⟨dk6_wchain_of_linked ws _ (by cases ws <;> exact hhead) hws_lt hlink hlast, htail⟩
        · rw [List.getElem?_set_ne (Ne.symm hEq)]
          have ⟨h1, h2⟩ := hch.2.2.1 l hl
          have hl2 : l < 2 * mv := n_mul_lt_mul hl hnv_le
          rw [hpres (4224 + 11 * mv + l) (k_reg_same_ne hEq) (k_reg_ne_lo 11 2 45 hl2 rfl)
              (fun _ _ => k_reg_ne_lo 11 2 13 hl2 rfl),
            hpres (4224 + 45 * mv + l) (k_reg_ne_hi 11 2 45 hlit2 rfl) (k_reg_same_ne hEq)
              (fun w hw => k_reg_ne_hi 13 8 45 (hws_lt w hw) rfl)]
          refine ⟨dk6_wchain_congr (fun w hmem => ?_) h1, h2⟩
          have hw_b : w < 8 * mv := n_2lt8 (hch.2.2.2.1 l hl w hmem).1 hnc_le
          refine hpres _ (k_reg_ne_hi 11 2 13 hlit2 rfl) (k_reg_ne_lo 13 8 45 hw_b rfl)
            (fun w' hw' heq => ?_)
          have hww' : w = w' := Nat.add_left_cancel heq; subst hww'
          have hmem_l : w ∈ chains[l]'(by rw [hch.1]; exact hl) := by
            rwa [List.getElem?_eq_getElem (by rw [hch.1]; exact hl), Option.getD_some] at hmem
          exact list_flatten_nodup_disj chains hch.2.1 l lit (by rw [hch.1]; exact hl) hlit_ch
            hEq w hmem_l (hws_sub' w hw')
      · have hw0 := hch.2.2.2.1 l hl w (hmem_old l hl w hw)
        have hc_lt := n_div2_lt hw0.1
        rw [hsz_eq _ hc_lt, hlit_eq _ hc_lt 0 (Nat.lt_of_lt_of_le (by decide) hw0.2.1),
          hlit_eq _ hc_lt 1 (Nat.lt_of_lt_of_le (by decide) hw0.2.1),
          hhi (k_reg_ge_base 21 21 rfl) (k_reg_ne_lo 21 8 45 (n_2lt8 hw0.1 hnc_le) rfl)]
        exact hw0
      · have hw1_old := hmem_old l1 hl1 w1 hw1
        have hw10 := hch.2.2.2.1 l1 hl1 w1 hw1_old
        have hc_lt := n_div2_lt hw10.1
        rw [hlit_eq _ hc_lt 0 (Nat.lt_of_lt_of_le (by decide) hw10.2.1),
          hlit_eq _ hc_lt 1 (Nat.lt_of_lt_of_le (by decide) hw10.2.1)]
        exact hch.2.2.2.2 l1 hl1 l2 hl2 w1 hw1_old w2 (hmem_old l2 hl2 w2 hw2) hne hdiv)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
