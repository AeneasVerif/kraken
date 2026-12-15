/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Spec.Definition
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb

/-!
# Helpers for `kissat_def_kitten_propagate` (`Proofs.Definition.Fa1PropHelpers`)

Provides:
1. Frame-parameterized specs `defKittenAddTicksSpecWith`, `fa1KittenAssignSpecWith`, and
   `fa1KittenPropagateSpecWith` over
   `Fa1Frame := BitVec 64 → FullHdr → Nat → (Mem 64 → Prop) → Prop`.
2. `FidPropKeep` footprint invariant, `PropWatchSem` semantic watch-cursor invariant,
   `D7d` clause-3-perm / watch-move soundness lemmas, and callee wrappers.
3. Long-clause watch replacement helper `fidPropReplExpr` & `fidProp_repl_wp` (`D7d`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition

/-! ## 1. Frame-Parameterized Specs -/

/-- Abstract heap-frame predicate for `DFa1` legacy shim adaptation. -/
public abbrev Fa1Frame := BitVec 64 → FullHdr → Nat → (Mem 64 → Prop) → Prop

/-- Frame-parameterized contract for `kissat_def_kitten_add_ticks`. -/
@[expose] public def defKittenAddTicksSpecWith (Fr : Fa1Frame) : Spec [i64, i64] [] :=
  fun (hp, _delta, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      fidK6MinLen ≤ scr.length ∧ Fr hp h scr.length R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (tk' : BitVec 32) (m' : Mem 64),
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf (scr.set fkhTicks tk') ⋆ R) m' →
        Q () m'

/-- Frame-parameterized contract for `kissat_def_kitten_assign`. -/
@[expose] public def fa1KittenAssignSpecWith (Fr : Fa1Frame) : Spec [i64, i32, i32] [] :=
  fun (hp, lit, rsn_cid, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      FidK6BufOk scr ∧ Fr hp h scr.length R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        FidK6BufOk scr' →
        DefK6AssignFrame scr scr' →
        (DefK6AssignPre scr lit rsn_cid →
          DefK6Inv scr' ∧
          ∀ l < 2 * (scr[fkhNv]?.getD 0#32).toNat,
            scr[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]?.getD 0#32 ≠ 0#32 →
            scr'[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]? =
              scr[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]?) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

/-- Frame-parameterized contract for `kissat_def_kitten_propagate`. -/
@[expose] public def fa1KittenPropagateSpecWith (Fr : Fa1Frame) : Spec [i64] [i32] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧ Fr hp h scr.length R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (r : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        FidK6BufOk scr' → scr'.length = scr.length →
        (∀ i < 4193, scr'[i]? = scr[i]?) →
        scr'[fkhOrigNc]? = scr[fkhOrigNc]? →
        scr'[fkhLvl]? = scr[fkhLvl]? →
        (∀ i, 4199 ≤ i → i < 4204 → scr'[i]? = scr[i]?) →
        scr'[fkhTickLim]? = scr[fkhTickLim]? →
        scr'[fkhAcap]? = scr[fkhAcap]? →
        (∀ i, 4208 ≤ i → i < 4211 → scr'[i]? = scr[i]?) →
        (∀ i, 4212 ≤ i → i < 4224 → scr'[i]? = scr[i]?) →
        (scr[fkhNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat →
        (∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
          scr'[4224 + 37 * mv + cid]? = scr[4224 + 37 * mv + cid]?) →
        DefK6PropPost scr r scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (r, ()) m'

public theorem defKittenPropagateSpec_le_with :
    defKittenPropagateSpec.Le (fa1KittenPropagateSpecWith (fun _ _ _ _ => True)) :=
  fun _ _ _ _ ⟨h, scr, R, hok, hm, hQ⟩ => ⟨h, scr, R, hok, trivial, hm, hQ⟩

/-! ## 1b. Pure `Nat` & Scratch-Region Micro-Kit -/

private theorem p_eq_of_lt_succ {a b : Nat} (h1 : a < b + 1) (h2 : ¬ a < b) : a = b :=
  Nat.le_antisymm (Nat.le_of_lt_succ h1) (Nat.le_of_not_lt h2)
private theorem p_div2_lt {l n : Nat} (h : l < 2 * n) : l / 2 < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm 2 n ▸ h)
private theorem p_mul2_le {a b : Nat} (h : a ≤ b) : 2 * a ≤ 2 * b := Nat.mul_le_mul_left 2 h
private theorem p_lt2_cases {k : Nat} (h : k < 2) : k = 0 ∨ k = 1 :=
  match k, h with
  | 0, _ => Or.inl rfl | 1, _ => Or.inr rfl
  | n + 2, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 n))
private theorem p_lt_2nc_8mv {u nc mv : Nat} (hu : u < 2 * nc) (hnc : nc ≤ 4 * mv) : u < 8 * mv :=
  Nat.lt_of_lt_of_le hu (Nat.mul_assoc 2 4 mv ▸ p_mul2_le hnc)
private theorem p_mul1 {a b : Nat} (h : a < b) : a < 1 * b := (Nat.one_mul b).symm ▸ h
private theorem p_hdr_lt {i mv acap len : Nat} (hfit : 4224 + 47 * mv + acap ≤ len)
    (hi : decide (i < 4224) = true) : i < len :=
  Nat.lt_of_lt_of_le (of_decide_eq_true hi)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hfit))
private theorem p_hdr_lt_base (k : Nat) {i mv : Nat} (hi : i < 4224) : i < 4224 + k * mv :=
  Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
private theorem p_hdr_ne_reg {i a b : Nat} (hi : i < 4224) : i ≠ 4224 + a + b :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
private theorem p_reg_lt_base (k1 c1 k2 : Nat) {mv x : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x < 4224 + k2 * mv := by
  have h1 : (k1 + c1) * mv ≤ k2 * mv := Nat.mul_le_mul_right mv (of_decide_eq_true hk)
  rw [Nat.add_mul] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _)
    (Nat.add_assoc 4224 (k1 * mv) (c1 * mv) ▸ Nat.add_le_add_left h1 4224)
private theorem p_reg_lt_reg (k1 c1 k2 : Nat) {mv x y : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x < 4224 + k2 * mv + y :=
  Nat.lt_of_lt_of_le (p_reg_lt_base k1 c1 k2 hx hk) (Nat.le_add_right _ _)
private theorem p_reg_ge_base (k1 k2 : Nat) {mv x : Nat} (hk : decide (k1 ≤ k2) = true) :
    4224 + k1 * mv ≤ 4224 + k2 * mv + x :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right mv (of_decide_eq_true hk)) 4224)
    (Nat.le_add_right _ _)
private theorem p_reg_lt_len (k c : Nat) {mv x acap len : Nat} (hx : x < c * mv)
    (hfit : 4224 + 47 * mv + acap ≤ len) (hk : decide (k + c ≤ 47) = true) :
    4224 + k * mv + x < len := Nat.lt_of_lt_of_le (p_reg_lt_reg k c 47 hx hk) hfit
private theorem p_reg_ne_lo (k1 c1 k2 : Nat) {mv x y : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x ≠ 4224 + k2 * mv + y :=
  Nat.ne_of_lt (p_reg_lt_reg k1 c1 k2 hx hk)
private theorem p_reg_ne_hi (k1 c1 k2 : Nat) {mv x y : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k2 * mv + y ≠ 4224 + k1 * mv + x :=
  (p_reg_ne_lo k1 c1 k2 hx hk).symm
private theorem p_reg0_lt_reg (k2 : Nat) {mv x y : Nat} (hx : x < mv)
    (hk : decide (1 ≤ k2) = true) : 4224 + x < 4224 + k2 * mv + y := by
  have h1 := p_reg_lt_reg 0 1 k2 (y := y) (p_mul1 hx) hk
  rwa [Nat.zero_mul, Nat.add_zero] at h1
private theorem p_reg1_lt_reg (k2 : Nat) {mv x y : Nat} (hx : x < mv)
    (hk : decide (2 ≤ k2) = true) : 4224 + mv + x < 4224 + k2 * mv + y := by
  have h1 := p_reg_lt_reg 1 1 k2 (y := y) (p_mul1 hx) hk
  rwa [Nat.one_mul] at h1
private theorem p_ar_lt_len {mv x acap len : Nat} (hx : x < acap)
    (hfit : 4224 + 47 * mv + acap ≤ len) : 4224 + 47 * mv + x < len :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _) hfit
private theorem p_same_ne {a x y : Nat} (h : x ≠ y) : a + x ≠ a + y :=
  fun heq => h (Nat.add_left_cancel heq)
private theorem p_ne_of_lt_le {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : a ≠ c :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 h2)
private theorem p_lt32_of_lt8mv {x mv : Nat} (hx : x < 8 * mv) (hmv : mv ≤ 8192) : x < 2 ^ 32 :=
  Nat.lt_of_lt_of_le hx (Nat.le_trans (Nat.mul_le_mul_left 8 hmv) (by decide))
private theorem p_lt31_of_lt2nv {x nv mv : Nat} (hx : x < 2 * nv) (hnv : nv ≤ mv)
    (hmv : mv ≤ 8192) : x < 2 ^ 31 :=
  Nat.lt_of_lt_of_le hx (Nat.le_trans (p_mul2_le (Nat.le_trans hnv hmv)) (by decide))
private theorem p_bv32_msb_zero {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    (x &&& 0x80000000#32) = 0#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 from rfl,
    show (0#32 : BitVec 32).toNat = 0 from rfl]
  refine Nat.eq_of_testBit_eq fun k => ?_
  simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases hk : 31 = k
  · subst hk; simp [Nat.testBit_lt_two_pow hx]
  · simp [hk]
private theorem p_off_add_lt_of_end {scr : List (BitVec 32)} {cid off k : Nat}
    (hend : dk6End scr cid ≤ off) (hk : k < dk6Sz scr cid) : dk6Off scr cid + k < off := by
  unfold dk6End at hend; split at hend
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.le_trans (Nat.le_add_right _ _) hend)
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hend
private theorem p_off_sz_add_lt_of_end {scr : List (BitVec 32)} {cid off j : Nat}
    (hend : dk6End scr cid ≤ off) (hlrn : dk6IsLrn scr cid) (hj : j < dk6Aux scr cid) :
    dk6Off scr cid + dk6Sz scr cid + j < off := by
  unfold dk6End at hend; split at hend
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hend
  · exact absurd hlrn ‹_›
private theorem p_eq_or_xor1 {l a : Nat} (h : l / 2 = a / 2) : l = a ∨ l = a ^^^ 1 := by
  rw [fa1_nat_xor1_eq]
  have hd_l := (Nat.div_add_mod l 2).symm; have hd_a := (Nat.div_add_mod a 2).symm
  generalize hq : a / 2 = q at h hd_a; rw [h] at hd_l
  rcases p_lt2_cases (Nat.mod_lt l (by decide : 0 < 2)) with hml | hml <;>
    rcases p_lt2_cases (Nat.mod_lt a (by decide : 0 < 2)) with hma | hma <;>
    rw [hml] at hd_l <;> rw [hma] at hd_a ⊢
  · exact Or.inl (hd_l.trans hd_a.symm)
  · exact Or.inr (by
      rw [hd_l, hd_a, Nat.add_zero, show 2 * 1 = 2 from rfl, Nat.add_assoc]
      exact (Nat.add_sub_cancel _ 2).symm)
  · exact Or.inr (by rw [hd_l, hd_a, Nat.add_zero, show 2 * 0 = 0 from rfl, Nat.sub_zero])
  · exact Or.inl (hd_l.trans hd_a.symm)

/-! ## 2. `FidPropKeep` Preservation & Call Helpers -/

public structure FidPropKeep (scr0 : List (BitVec 32)) (mv : Nat)
    (scr : List (BitVec 32)) : Prop where
  buf : FidK6BufOk scr
  len : scr.length = scr0.length
  lo : ∀ i < 4193, scr[i]? = scr0[i]?
  origNc : scr[fkhOrigNc]? = scr0[fkhOrigNc]?
  lvl : scr[fkhLvl]? = scr0[fkhLvl]?
  mid1 : ∀ i, 4199 ≤ i → i < 4204 → scr[i]? = scr0[i]?
  tlim : scr[fkhTickLim]? = scr0[fkhTickLim]?
  acap : scr[fkhAcap]? = scr0[fkhAcap]?
  mid2 : ∀ i, 4208 ≤ i → i < 4211 → scr[i]? = scr0[i]?
  hi : ∀ i, 4212 ≤ i → i < 4224 → scr[i]? = scr0[i]?
  nc_le : (scr0[fkhNc]?.getD 0#32).toNat ≤ (scr[fkhNc]?.getD 0#32).toNat
  cl_old : ∀ cid < (scr0[fkhNc]?.getD 0#32).toNat,
    scr[4224 + 29 * mv + cid]? = scr0[4224 + 29 * mv + cid]? ∧
    scr[4224 + 33 * mv + cid]? = scr0[4224 + 33 * mv + cid]? ∧
    scr[4224 + 37 * mv + cid]? = scr0[4224 + 37 * mv + cid]?

public theorem fidPropKeep_refl {scr0 : List (BitVec 32)} {mv : Nat}
    (hok : FidK6BufOk scr0) : FidPropKeep scr0 mv scr0 :=
  ⟨hok, rfl, fun _ _ => rfl, rfl, rfl, fun _ _ _ => rfl, rfl, rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl, Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

public theorem fidPropKeep_mv {scr0 scra : List (BitVec 32)} {mv : BitVec 32}
    (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv) (hk : FidPropKeep scr0 mv.toNat scra) :
    scra[fkhMaxV]?.getD 0#32 = mv := by
  rw [hk.hi fkhMaxV (by decide) (by decide), hmv_eq]

public theorem fidPropKeep_set_noncl {scr0 scra : List (BitVec 32)} {mv : BitVec 32} {idx : Nat}
    {v : BitVec 32} (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv)
    (hk : FidPropKeep scr0 mv.toNat scra)
    (hidx : idx = fkhProp ∨ idx = fkhTicks ∨
      (4224 + 11 * mv.toNat ≤ idx ∧ idx < 4224 + 29 * mv.toNat) ∨
      4224 + 45 * mv.toNat ≤ idx) :
    FidPropKeep scr0 mv.toNat (scra.set idx v) := by
  have hmva := fidPropKeep_mv hmv_eq hk; have hnc_a := hk.buf.2.2.2.2.1; rw [hmva] at hnc_a
  have heq_hdr : ∀ i, i < 4224 → i ≠ fkhProp → i ≠ fkhTicks →
      (scra.set idx v)[i]? = scra[i]? := fun i hi h1 h2 =>
    List.getElem?_set_ne (by
      rcases hidx with rfl | rfl | ⟨hge, _⟩ | hge
      · exact h1.symm
      · exact h2.symm
      · exact (p_ne_of_lt_le hi (Nat.le_trans (Nat.le_add_right _ _) hge)).symm
      · exact (p_ne_of_lt_le hi (Nat.le_trans (Nat.le_add_right _ _) hge)).symm)
  have hne_cl : ∀ c < 4 * mv.toNat, idx ≠ 4224 + 29 * mv.toNat + c ∧
      idx ≠ 4224 + 33 * mv.toNat + c ∧ idx ≠ 4224 + 37 * mv.toNat + c := fun c hc => by
    rcases hidx with rfl | rfl | ⟨_, hlt⟩ | hge
    · exact ⟨p_hdr_ne_reg (by decide), p_hdr_ne_reg (by decide), p_hdr_ne_reg (by decide)⟩
    · exact ⟨p_hdr_ne_reg (by decide), p_hdr_ne_reg (by decide), p_hdr_ne_reg (by decide)⟩
    · exact ⟨p_ne_of_lt_le hlt (p_reg_ge_base 29 29 rfl),
        p_ne_of_lt_le hlt (p_reg_ge_base 29 33 rfl), p_ne_of_lt_le hlt (p_reg_ge_base 29 37 rfl)⟩
    · exact ⟨(p_ne_of_lt_le (p_reg_lt_base 29 4 45 hc rfl) hge).symm,
        (p_ne_of_lt_le (p_reg_lt_base 33 4 45 hc rfl) hge).symm,
        (p_ne_of_lt_le (p_reg_lt_base 37 4 45 hc rfl) hge).symm⟩
  have hbuf' : FidK6BufOk (scra.set idx v) :=
    fidK6BufOk_of_pres hk.buf List.length_set
      (heq_hdr fkhMaxV (by decide) (by decide) (by decide))
      (heq_hdr fkhNc (by decide) (by decide) (by decide))
      (heq_hdr fkhAlen (by decide) (by decide) (by decide))
      (heq_hdr fkhAcap (by decide) (by decide) (by decide)) fun c hc => by
        rw [hmva]; have h := hne_cl c (Nat.lt_of_lt_of_le hc hnc_a)
        exact ⟨List.getElem?_set_ne h.1, by rw [List.getElem?_set_ne h.2.1],
          by rw [List.getElem?_set_ne h.2.1], List.getElem?_set_ne h.2.2⟩
  refine ⟨hbuf', by rw [List.length_set, hk.len],
    fun i hi => (heq_hdr i (Nat.lt_trans hi (by decide))
      (Nat.ne_of_lt (Nat.lt_trans hi (by decide)))
      (Nat.ne_of_lt (Nat.lt_trans hi (by decide)))).trans (hk.lo i hi),
    (heq_hdr fkhOrigNc (by decide) (by decide) (by decide)).trans hk.origNc,
    (heq_hdr fkhLvl (by decide) (by decide) (by decide)).trans hk.lvl,
    fun i h1 h2 => (heq_hdr i (Nat.lt_trans h2 (by decide))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) h1)) (Nat.ne_of_lt h2)).trans (hk.mid1 i h1 h2),
    (heq_hdr fkhTickLim (by decide) (by decide) (by decide)).trans hk.tlim,
    (heq_hdr fkhAcap (by decide) (by decide) (by decide)).trans hk.acap,
    fun i h1 h2 => (heq_hdr i (Nat.lt_trans h2 (by decide))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) h1))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) h1))).trans (hk.mid2 i h1 h2),
    fun i h1 h2 => (heq_hdr i h2
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) h1))
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) h1))).trans (hk.hi i h1 h2),
    by rw [heq_hdr fkhNc (by decide) (by decide) (by decide)]; exact hk.nc_le, fun c hc => by
      have h := hne_cl c (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hc hk.nc_le) hnc_a)
      rw [List.getElem?_set_ne h.1, List.getElem?_set_ne h.2.1, List.getElem?_set_ne h.2.2]
      exact hk.cl_old c hc⟩

private theorem keep_set_mid (k c : Nat) {scr0 scra : List (BitVec 32)} {mv v : BitVec 32}
    {x : Nat} (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv) (hk : FidPropKeep scr0 mv.toNat scra)
    (hx : x < c * mv.toNat) (h1 : decide (11 ≤ k) = true) (h2 : decide (k + c ≤ 29) = true) :
    FidPropKeep scr0 mv.toNat (scra.set (4224 + k * mv.toNat + x) v) :=
  fidPropKeep_set_noncl hmv_eq hk (Or.inr (Or.inr (Or.inl
    ⟨p_reg_ge_base 11 k h1, p_reg_lt_base k c 29 hx h2⟩)))
private theorem keep_set_hi (k : Nat) {scr0 scra : List (BitVec 32)} {mv v : BitVec 32} {x : Nat}
    (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv) (hk : FidPropKeep scr0 mv.toNat scra)
    (h1 : decide (45 ≤ k) = true) :
    FidPropKeep scr0 mv.toNat (scra.set (4224 + k * mv.toNat + x) v) :=
  fidPropKeep_set_noncl hmv_eq hk (Or.inr (Or.inr (Or.inr (p_reg_ge_base 45 k h1))))

private theorem fidPropKeep_of_assign {scr0 scra scrb : List (BitVec 32)} {mv : BitVec 32}
    (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv) (hk : FidPropKeep scr0 mv.toNat scra)
    (hbufb : FidK6BufOk scrb) (hfr : DefK6AssignFrame scra scrb) :
    FidPropKeep scr0 mv.toNat scrb := by
  have hmva := fidPropKeep_mv hmv_eq hk; have hhdr := hfr.2.1
  have hf : ∀ i, decide (i < 4224 ∧ i ≠ fkhNc ∧ i ≠ fkhTrlEnd ∧ i ≠ fkhUnass ∧ i ≠ fkhTicks ∧
      i ≠ fkhAlen ∧ i ≠ fkhNunits) = true → scrb[i]? = scra[i]? := fun i h => by
    have ⟨a, b, c, d, e, f, g⟩ := of_decide_eq_true h; exact hhdr i a b c d e f g
  have hgt : ∀ {a i : Nat}, a < i → i ≠ a := Nat.ne_of_gt
  have hlt : ∀ {a i : Nat}, i < a → i ≠ a := Nat.ne_of_lt
  refine ⟨hbufb, hfr.1.trans hk.len,
    fun i hi => (hhdr i (Nat.lt_trans hi (by decide)) (hlt (Nat.lt_of_lt_of_le hi (by decide)))
      (hlt (Nat.lt_trans hi (by decide))) (hlt (Nat.lt_trans hi (by decide)))
      (hlt (Nat.lt_trans hi (by decide))) (hlt (Nat.lt_trans hi (by decide)))
      (hlt (Nat.lt_trans hi (by decide)))).trans (hk.lo i hi),
    (hf fkhOrigNc rfl).trans hk.origNc, (hf fkhLvl rfl).trans hk.lvl,
    fun i h1 h2 => (hhdr i (Nat.lt_trans h2 (by decide))
      (hgt (Nat.lt_of_lt_of_le (by decide) h1)) (hgt (Nat.lt_of_lt_of_le (by decide) h1))
      (hgt (Nat.lt_of_lt_of_le (by decide) h1)) (hlt h2) (hlt (Nat.lt_trans h2 (by decide)))
      (hlt (Nat.lt_trans h2 (by decide)))).trans (hk.mid1 i h1 h2),
    (hf fkhTickLim rfl).trans hk.tlim, (hf fkhAcap rfl).trans hk.acap,
    fun i h1 h2 => (hhdr i (Nat.lt_trans h2 (by decide))
      (hgt (Nat.lt_of_lt_of_le (by decide) h1)) (hgt (Nat.lt_of_lt_of_le (by decide) h1))
      (hgt (Nat.lt_of_lt_of_le (by decide) h1)) (hgt (Nat.lt_of_lt_of_le (by decide) h1))
      (hgt (Nat.lt_of_lt_of_le (by decide) h1))
      (hlt (Nat.lt_of_lt_of_le h2 (by decide)))).trans (hk.mid2 i h1 h2),
    fun i h1 h2 => (hhdr i h2 (hgt (Nat.lt_of_lt_of_le (by decide) h1))
      (hgt (Nat.lt_of_lt_of_le (by decide) h1)) (hgt (Nat.lt_of_lt_of_le (by decide) h1))
      (hgt (Nat.lt_of_lt_of_le (by decide) h1)) (hgt (Nat.lt_of_lt_of_le (by decide) h1))
      (hgt (Nat.lt_of_lt_of_le (by decide) h1))).trans (hk.hi i h1 h2),
    Nat.le_trans hk.nc_le hfr.2.2.1, fun c hc => by
      have h1 := hfr.2.2.2.2.2.2.2.2.1 c (Nat.lt_of_lt_of_le hc hk.nc_le); rw [hmva] at h1
      have h0 := hk.cl_old c hc
      exact ⟨h1.1.trans h0.1, h1.2.1.trans h0.2.1, h1.2.2.trans h0.2.2⟩⟩

/-! ## 3. Semantic Watch-Cursor State (`PropWatchSem`) & `D7d` Soundness Lemmas -/

public structure PropWatchSemWith (scr0 scra : List (BitVec 32))
    (mv nc0 flit prev w : BitVec 32)
    (chains : List (List Nat)) (pre suf : List Nat) : Prop where
  inv : DefK6Inv scra
  orig : DefK6OrigPres scr0 scra
  flit_false : scra[4224 + 9 * mv.toNat + flit.toNat]?.getD 0#32 = 2#32
  w_ok : DefK6WatchesOkWith scra chains
  split : chains[flit.toNat]?.getD [] = pre ++ suf
  prev_ok : (pre = [] ∧ 2 * nc0.toNat ≤ prev.toNat) ∨
    (pre ≠ [] ∧ pre.getLast? = some prev.toNat ∧ prev.toNat < 2 * nc0.toNat)
  suf_chain : DefK6WChain scra mv.toNat w suf

public structure PropWatchSem (scr0 scra : List (BitVec 32))
    (mv nc0 flit prev w : BitVec 32) : Prop where
  ex : ∃ chains pre suf, PropWatchSemWith scr0 scra mv nc0 flit prev w chains pre suf

public theorem propWatchSem_inv {scr0 scra : List (BitVec 32)} {mv nc0 flit prev w : BitVec 32}
    (h : PropWatchSem scr0 scra mv nc0 flit prev w) :
    DefK6Inv scra ∧ DefK6OrigPres scr0 scra := by
  rcases h.ex with ⟨_, _, _, hw⟩; exact ⟨hw.inv, hw.orig⟩

private theorem propWatchSem_flit_false {scr0 scra : List (BitVec 32)}
    {mv nc0 flit prev w : BitVec 32} (h : PropWatchSem scr0 scra mv nc0 flit prev w) :
    scra[4224 + 9 * mv.toNat + flit.toNat]?.getD 0#32 = 2#32 := by
  rcases h.ex with ⟨_, _, _, hw⟩; exact hw.flit_false

public theorem propWatchSem_init {scr0 scra : List (BitVec 32)} {mv nc0 flit : BitVec 32}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv) (hnc0_le : nc0.toNat ≤ 4 * mv.toNat)
    (hmv_hi : mv.toNat ≤ 8192)
    (hinv : DefK6Inv scra) (horig : DefK6OrigPres scr0 scra)
    (hflit : flit.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hfalse : scra[4224 + 9 * mv.toNat + flit.toNat]?.getD 0#32 = 2#32) :
    PropWatchSem scr0 scra mv nc0 flit 0xFFFFFFFF#32
      (scra[4224 + 11 * mv.toNat + flit.toNat]?.getD 0#32) := by
  rcases hinv.2.2.2.1 with ⟨chains, hw⟩
  have hch := hw.2.2.1 flit.toNat hflit; rw [hmv_eq] at hch
  have hfit := fidK6BufOk_fit hinv.1; have hnv := hinv.2.1.1; rw [hmv_eq] at hfit hnv
  have h4224 : 4224 + 11 * mv.toNat + flit.toNat < scra.length :=
    p_reg_lt_len 11 2 (Nat.lt_of_lt_of_le hflit (p_mul2_le hnv)) hfit rfl
  have hhd_eq : scra[4224 + 11 * mv.toNat + flit.toNat]?.getD 0xFFFFFFFF#32 =
      scra[4224 + 11 * mv.toNat + flit.toNat]?.getD 0#32 := by
    rw [List.getElem?_eq_getElem h4224]; rfl
  rw [hhd_eq] at hch
  have h2nc : 2 * nc0.toNat ≤ 4294967295 :=
    Nat.le_trans (Nat.mul_assoc 2 4 mv.toNat ▸ p_mul2_le hnc0_le)
      (Nat.le_trans (Nat.mul_le_mul_left 8 hmv_hi) (by decide))
  exact ⟨⟨chains, [], chains[flit.toNat]?.getD [], hinv, horig, hfalse, hw, rfl,
    Or.inl ⟨rfl, h2nc⟩, hch.1⟩⟩

private theorem propWatchSemWith_cons {scr0 scra : List (BitVec 32)}
    {mv nc0 flit prev w : BitVec 32} {chains : List (List Nat)} {pre suf : List Nat}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hnc0_le : nc0.toNat ≤ 4 * mv.toNat)
    (hw_lt : w.toNat < 2 * nc0.toNat)
    (hsem : PropWatchSemWith scr0 scra mv nc0 flit prev w chains pre suf) :
    ∃ suf' : List Nat,
      suf = w.toNat :: suf' ∧
      DefK6WChain scra mv.toNat (scra[4224 + 13 * mv.toNat + w.toNat]?.getD 0#32) suf' ∧
      w.toNat ∈ chains[flit.toNat]?.getD [] := by
  have hw8 : w.toNat < 8 * mv.toNat := p_lt_2nc_8mv hw_lt hnc0_le
  have hfit := fidK6BufOk_fit hsem.inv.1; rw [hmv_eq] at hfit
  have h4224 : 4224 + 13 * mv.toNat + w.toNat < scra.length := p_reg_lt_len 13 8 hw8 hfit rfl
  have hnx_eq : scra[4224 + 13 * mv.toNat + w.toNat]?.getD 0xFFFFFFFF#32 =
      scra[4224 + 13 * mv.toNat + w.toNat]?.getD 0#32 := by
    rw [List.getElem?_eq_getElem h4224]; rfl
  have hch := hsem.suf_chain; generalize hwe : w = w' at hch
  cases hch with
  | nil =>
    have h1 := congrArg BitVec.toNat hwe; change w.toNat = 4294967295 at h1
    exact absurd h1 (Nat.ne_of_lt (Nat.lt_of_lt_of_le hw8
      (Nat.le_trans (Nat.mul_le_mul_left 8 hmv_hi) (by decide))))
  | @cons hd tl hlt hrest =>
    have hhd : hd = w.toNat := by
      have h1 := congrArg BitVec.toNat hwe
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (p_lt32_of_lt8mv hlt hmv_hi)] at h1; exact h1.symm
    subst hhd
    have hbv : (BitVec.ofNat 32 w.toNat).toNat = w.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt]
    rw [hnx_eq] at hrest
    refine ⟨tl, by rw [hbv], by rw [hbv]; exact hrest, by rw [hsem.split, hbv]; simp⟩

public theorem propWatchSem_step_keep {scr0 scra : List (BitVec 32)}
    {mv nc0 flit prev w nxt : BitVec 32}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hnc0_le : nc0.toNat ≤ 4 * mv.toNat)
    (hw_lt : w.toNat < 2 * nc0.toNat)
    (hnxt : nxt = scra[4224 + 13 * mv.toNat + w.toNat]?.getD 0#32)
    (hsem : PropWatchSem scr0 scra mv nc0 flit prev w) :
    PropWatchSem scr0 scra mv nc0 flit w nxt := by
  rcases hsem.ex with ⟨chains, pre, suf, hsem⟩
  obtain ⟨suf', hsuf, hrest, _⟩ := propWatchSemWith_cons hmv_eq hmv_hi hnc0_le hw_lt hsem
  exact ⟨⟨chains, pre ++ [w.toNat], suf', hsem.inv, hsem.orig, hsem.flit_false, hsem.w_ok,
    by rw [hsem.split, hsuf, List.append_assoc]; rfl,
    Or.inr ⟨by simp, by simp, hw_lt⟩, hnxt ▸ hrest⟩⟩

public theorem propWatchSem_wblit_ok {scr0 scra : List (BitVec 32)}
    {mv nc0 flit prev w other : BitVec 32}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hnc0_le : nc0.toNat ≤ 4 * mv.toNat)
    (hflit : flit.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hw_lt : w.toNat < 2 * nc0.toNat)
    (hother : other.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hsem : PropWatchSem scr0 scra mv nc0 flit prev w) :
    PropWatchSem scr0 (scra.set (4224 + 21 * mv.toNat + w.toNat) other) mv nc0 flit prev w := by
  rcases hsem.ex with ⟨chains, pre, suf, hsem⟩
  have hok := hsem.inv.1; have hfit := fidK6BufOk_fit hok
  have hnc_le := hok.2.2.2.2.1; have hnv_le := hsem.inv.2.1.1
  rw [hmv_eq] at hfit hnc_le hnv_le
  have hw8 : w.toNat < 8 * mv.toNat := p_lt_2nc_8mv hw_lt hnc0_le
  let scr' := scra.set (4224 + 21 * mv.toNat + w.toNat) other
  have hne : ∀ idx, idx ≠ 4224 + 21 * mv.toNat + w.toNat → scr'[idx]? = scra[idx]? :=
    fun _ h => List.getElem?_set_ne h.symm
  have hmv' := hne fkhMaxV (p_hdr_ne_reg (by decide))
  have hnv' := hne fkhNv (p_hdr_ne_reg (by decide))
  have hnc' := hne fkhNc (p_hdr_ne_reg (by decide))
  have honc' := hne fkhOrigNc (p_hdr_ne_reg (by decide))
  have hal' := hne fkhAlen (p_hdr_ne_reg (by decide))
  have hcl_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat,
      scr'[4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? =
        scra[4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr'[4224 + 33 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? =
        scra[4224 + 33 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr'[4224 + 37 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? =
        scra[4224 + 37 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? := fun c _ => by
    rw [hmv_eq]
    exact ⟨hne _ (p_reg_ne_hi 21 8 29 hw8 rfl), hne _ (p_reg_ne_hi 21 8 33 hw8 rfl),
      hne _ (p_reg_ne_hi 21 8 37 hw8 rfl)⟩
  have har_eq : ∀ k < (scra[fkhAlen]?.getD 0#32).toNat,
      scr'[4224 + 47 * (scra[fkhMaxV]?.getD 0#32).toNat + k]? =
        scra[4224 + 47 * (scra[fkhMaxV]?.getD 0#32).toNat + k]? := fun _ _ => by
    rw [hmv_eq]; exact hne _ (p_reg_ne_hi 21 8 47 hw8 rfl)
  have hsz_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, dk6Sz scr' c = dk6Sz scra c := fun c hc => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv', (hcl_eq c hc).2.1]
  have hlit_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scra c,
      dk6Lit scr' c k = dk6Lit scra c k := fun c hc k hk => by
    dsimp only [dk6Lit]; rw [hmv', show dk6Off scr' c = dk6Off scra c from by
      dsimp only [dk6Off]; rw [hmv', (hcl_eq c hc).1], Nat.add_assoc]
    exact congrArg (fun o => (o.getD 0#32).toNat)
      (har_eq _ (p_off_add_lt_of_end (hsem.inv.2.1.2.2.1 c hc).1 hk))
  have hbuf' : FidK6BufOk scr' :=
    fidK6BufOk_of_pres hok List.length_set hmv' hnc' hal' (hne fkhAcap (p_hdr_ne_reg (by decide)))
      fun c hc => ⟨(hcl_eq c hc).1, by rw [(hcl_eq c hc).2.1], by rw [(hcl_eq c hc).2.1],
        (hcl_eq c hc).2.2⟩
  have hoth_nobin := p_bv32_msb_zero (p_lt31_of_lt2nv hother hnv_le hmv_hi)
  have hw_ok' : DefK6WatchesOkWith scr' chains := by
    refine ⟨by rw [hnv']; exact hsem.w_ok.1, hsem.w_ok.2.1, fun l hl => ?_, fun l hl u hu => ?_,
      fun l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne_w hdiv => ?_⟩
    · rw [hnv'] at hl; have h0 := hsem.w_ok.2.2.1 l hl; rw [hmv_eq] at h0; rw [hmv', hmv_eq]
      have hl2 := Nat.lt_of_lt_of_le hl (p_mul2_le hnv_le)
      exact ⟨dk6_wchain_congr (fun u hu => hne _ (p_reg_ne_lo 13 8 21
        (p_lt_2nc_8mv (hsem.w_ok.2.2.2.1 l hl u hu).1 hnc_le) rfl))
        (by rw [hne _ (p_reg_ne_lo 11 2 21 hl2 rfl)]; exact h0.1),
        by rw [hne _ (p_reg_ne_hi 21 8 45 hw8 rfl)]; exact h0.2⟩
    · rw [hnv'] at hl; have h0 := hsem.w_ok.2.2.2.1 l hl u hu; have hc_lt := p_div2_lt h0.1
      refine ⟨by rw [hnc']; exact h0.1, by rw [hsz_eq _ hc_lt]; exact h0.2.1,
        by rw [hlit_eq _ hc_lt 0 (Nat.lt_of_lt_of_le (by decide) h0.2.1),
          hlit_eq _ hc_lt 1 (Nat.lt_of_lt_of_le (by decide) h0.2.1)]; exact h0.2.2.1,
        fun hbin => ?_⟩
      rw [hmv', hmv_eq] at hbin
      by_cases huw : u = w.toNat
      · subst huw
        rw [List.getElem?_set_self (p_reg_lt_len 21 8 hw8 hfit rfl), Option.getD_some] at hbin
        exact absurd hoth_nobin hbin
      · rw [hne _ (p_same_ne huw)] at hbin; have hb0 := h0.2.2.2 (by rw [hmv_eq]; exact hbin)
        rw [hmv', hmv_eq, hne _ (p_same_ne huw), hsz_eq _ hc_lt,
          hlit_eq _ hc_lt 0 (Nat.lt_of_lt_of_le (by decide) h0.2.1),
          hlit_eq _ hc_lt 1 (Nat.lt_of_lt_of_le (by decide) h0.2.1)]
        simpa only [hmv_eq] using hb0
    · rw [hnv'] at hl1 hl2; have hw1' := hsem.w_ok.2.2.2.1 l1 hl1 w1 hw1
      have hc_lt := p_div2_lt hw1'.1
      rw [hlit_eq _ hc_lt 0 (Nat.lt_of_lt_of_le (by decide) hw1'.2.1),
        hlit_eq _ hc_lt 1 (Nat.lt_of_lt_of_le (by decide) hw1'.2.1)]
      exact hsem.w_ok.2.2.2.2 l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne_w hdiv
  have hinv' : DefK6Inv scr' :=
    ⟨hbuf', dk6_clauses_congr hmv' hnv' hnc' honc' hal' hcl_eq har_eq hsem.inv.2.1,
     dk6_units_congr hmv' (by rw [hnc']; exact Nat.le_refl _)
       (hne fkhNunits (p_hdr_ne_reg (by decide)))
       (fun _ _ => by rw [hmv_eq]; exact hne _ (p_reg_ne_hi 21 8 41 hw8 rfl))
       (fun c hc => by rw [(hcl_eq c hc).2.1]) hsem.inv.2.2.1, ⟨chains, hw_ok'⟩,
     dk6_trail_congr hmv' hnv' (by rw [hnc']; exact Nat.le_refl _)
       (hne fkhLvl (p_hdr_ne_reg (by decide))) (hne fkhTrlEnd (p_hdr_ne_reg (by decide)))
       (hne fkhIncons (p_hdr_ne_reg (by decide)))
       (fun v hv => by
         have hvm := Nat.lt_of_lt_of_le hv hnv_le; rw [hmv_eq]
         exact ⟨hne _ (Nat.ne_of_lt (p_reg0_lt_reg 21 hvm rfl)),
           hne _ (Nat.ne_of_lt (p_reg1_lt_reg 21 hvm rfl))⟩)
       (fun i hi => by rw [hmv_eq]; exact hne _ (p_reg_ne_lo 5 1 21
         (p_mul1 (Nat.lt_of_lt_of_le hi (Nat.le_trans hsem.inv.2.2.2.2.1.1 hnv_le))) rfl))
       (fun l hl => by rw [hmv_eq]; exact hne _ (p_reg_ne_lo 9 2 21
         (Nat.lt_of_lt_of_le hl (p_mul2_le hnv_le)) rfl))
       (fun c hc => ⟨hsz_eq c hc, fun j hj => ⟨j, hj, hlit_eq c hc j hj⟩, fun l ⟨m, hm, hlm⟩ =>
         ⟨m, by rw [hsz_eq c hc]; exact hm, by rw [hlit_eq c hc m hm]; exact hlm⟩⟩)
       hsem.inv.2.2.2.2.1,
     dk6_flagsClean_congr hmv' hnv' (fun v hv => by
       rw [hmv_eq, hne _ (p_reg_ne_lo 6 1 21 (p_mul1 (Nat.lt_of_lt_of_le hv hnv_le)) rfl)])
       hsem.inv.2.2.2.2.2⟩
  have horig' : DefK6OrigPres scra scr' :=
    ⟨honc', hmv', fun c hc => by
      have hcc := Nat.lt_of_lt_of_le hc hsem.inv.2.1.2.1
      exact ⟨by dsimp only [dk6Aux]; rw [hmv', (hcl_eq c hcc).2.2], hsz_eq c hcc,
        fun k hk => ⟨k, by rw [hsz_eq c hcc]; exact hk, hlit_eq c hcc k hk⟩⟩⟩
  exact ⟨⟨chains, pre, suf, hinv', dk6_origPres_trans hsem.orig horig',
    by rw [hne _ (p_reg_ne_lo 9 2 21 (Nat.lt_of_lt_of_le hflit (p_mul2_le hnv_le)) rfl)]
       exact hsem.flit_false, hw_ok', hsem.split, hsem.prev_ok,
    dk6_wchain_congr (fun u hu => hne _ (p_reg_ne_lo 13 8 21
      (p_lt_2nc_8mv (hsem.w_ok.2.2.2.1 flit.toNat hflit u
        (by rw [hsem.split]; exact List.mem_append_right _ hu)).1 hnc_le) rfl)) hsem.suf_chain⟩⟩

public theorem propWatchSem_assign_step {scr0 scra scrb : List (BitVec 32)}
    {mv nc0 flit prev w : BitVec 32}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv)
    (hflit : flit.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hsem : PropWatchSem scr0 scra mv nc0 flit prev w)
    (hfr : DefK6AssignFrame scra scrb) (hinvb : DefK6Inv scrb)
    (hvals_nz : ∀ l < 2 * (scra[fkhNv]?.getD 0#32).toNat,
      scra[4224 + 9 * mv.toNat + l]?.getD 0#32 ≠ 0#32 →
      scrb[4224 + 9 * mv.toNat + l]? = scra[4224 + 9 * mv.toNat + l]?) :
    PropWatchSem scr0 scrb mv nc0 flit prev w := by
  rcases hsem.ex with ⟨chains, pre, suf, hsem⟩
  have hok := hsem.inv.1; have hfit := fidK6BufOk_fit hok
  have hnc_le := hok.2.2.2.2.1; have hnv_le := hsem.inv.2.1.1
  rw [hmv_eq] at hfit hnc_le hnv_le
  have hmv' := hfr.2.1 fkhMaxV (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hnv' := hfr.2.1 fkhNv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have honc' := hfr.2.1 fkhOrigNc (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hcl_eq := hfr.2.2.2.2.2.2.2.2.1; have har_eq := hfr.2.2.2.2.2.2.2.2.2
  have hsz_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, dk6Sz scrb c = dk6Sz scra c := fun c hc => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv', (hcl_eq c hc).2.1]
  have hlit_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scra c,
      dk6Lit scrb c k = dk6Lit scra c k := fun c hc k hk => by
    dsimp only [dk6Lit]; rw [hmv', show dk6Off scrb c = dk6Off scra c from by
      dsimp only [dk6Off]; rw [hmv', (hcl_eq c hc).1], Nat.add_assoc]
    exact congrArg (fun o => (o.getD 0#32).toNat)
      (har_eq _ (p_off_add_lt_of_end (hsem.inv.2.1.2.2.1 c hc).1 hk))
  have horig_ab : DefK6OrigPres scra scrb := ⟨honc', hmv', fun c hc => by
    have hcc := Nat.lt_of_lt_of_le hc hsem.inv.2.1.2.1
    exact ⟨by dsimp only [dk6Aux]; rw [hmv', (hcl_eq c hcc).2.2], hsz_eq c hcc,
      fun k hk => ⟨k, by rw [hsz_eq c hcc]; exact hk, hlit_eq c hcc k hk⟩⟩⟩
  have hwn_eq : ∀ u < 8 * mv.toNat,
      scrb[4224 + 13 * mv.toNat + u]? = scra[4224 + 13 * mv.toNat + u]? := fun u hu => by
    have h := hfr.2.2.2.2.2.2.1 (4224 + 13 * mv.toNat + u) (p_reg_lt_len 13 8 hu hfit rfl)
    rw [hmv_eq] at h; exact h (p_reg_ge_base 11 13 rfl) (p_reg_lt_base 13 8 29 hu rfl)
  have hw_ok' : DefK6WatchesOkWith scrb chains :=
    dk6_watches_congr hmv' hnv' hfr.2.2.1
      (fun l hl => by
        have hl2 := Nat.lt_of_lt_of_le hl (p_mul2_le hnv_le); rw [hmv_eq]
        have h1 := hfr.2.2.2.2.2.2.1 (4224 + 11 * mv.toNat + l) (p_reg_lt_len 11 2 hl2 hfit rfl)
        have h2 := hfr.2.2.2.2.2.2.2.1 (4224 + 45 * mv.toNat + l) (p_reg_lt_len 45 2 hl2 hfit rfl)
        rw [hmv_eq] at h1 h2; exact ⟨h1 (p_reg_ge_base 11 11 rfl) (p_reg_lt_base 11 2 29 hl2 rfl),
          h2 (p_reg_ge_base 43 45 rfl) (p_reg_lt_base 45 2 47 hl2 rfl)⟩)
      (fun u hu => by
        have hu8 := p_lt_2nc_8mv hu hnc_le; rw [hmv_eq]
        have h2 := hfr.2.2.2.2.2.2.1 (4224 + 21 * mv.toNat + u) (p_reg_lt_len 21 8 hu8 hfit rfl)
        rw [hmv_eq] at h2; exact ⟨hwn_eq u hu8, h2 (p_reg_ge_base 11 21 rfl)
          (p_reg_lt_base 21 8 29 hu8 rfl)⟩)
      (fun c hc => ⟨hsz_eq c hc, fun h2 => ⟨hlit_eq c hc 0 (Nat.lt_of_lt_of_le (by decide) h2),
        hlit_eq c hc 1 (Nat.lt_of_lt_of_le (by decide) h2)⟩⟩) hsem.w_ok
  exact ⟨⟨chains, pre, suf, hinvb, dk6_origPres_trans hsem.orig horig_ab,
    by rw [hvals_nz flit.toNat hflit (by rw [hsem.flit_false]; decide)]; exact hsem.flit_false,
    hw_ok', hsem.split, hsem.prev_ok, dk6_wchain_congr (fun u hu => hwn_eq u (p_lt_2nc_8mv
      (hsem.w_ok.2.2.2.1 flit.toNat hflit u
        (by rw [hsem.split]; exact List.mem_append_right _ hu)).1 hnc_le)) hsem.suf_chain⟩⟩

private theorem dk6_val2_on_trail {scr : List (BitVec 32)} {mv l : Nat}
    (hmv_eq : (scr[fkhMaxV]?.getD 0#32).toNat = mv)
    (htr : DefK6TrailOk scr) (hl : l < 2 * (scr[fkhNv]?.getD 0#32).toNat)
    (hv2 : scr[4224 + 9 * mv + l]?.getD 0#32 = 2#32) :
    ∃ i < (scr[fkhTrlEnd]?.getD 0#32).toNat,
      (scr[4224 + 5 * mv + i]?.getD 0#32).toNat = l ^^^ 1 := by
  have hnz : scr[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]?.getD 0#32 ≠ 0#32 := by
    rw [hmv_eq, hv2]; decide
  obtain ⟨i, hi, hdiv⟩ := (htr.2.2.2.2.1 l hl).mp hnz
  refine ⟨i, hi, ?_⟩
  have hti := htr.2.2.2.2.2.1 i hi; rw [hmv_eq] at hti hdiv
  rcases p_eq_or_xor1 hdiv with heq | heq
  · have h1 := hti.2.1; rw [heq, hv2] at h1; cases h1
  · exact heq

public theorem propWatchSem_bin_conflict {scr0 scra : List (BitVec 32)}
    {mv nc0 flit prev w bv : BitVec 32}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv) (hnc0_le : nc0.toNat ≤ 4 * mv.toNat)
    (hflit : flit.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hw_lt : w.toNat < 2 * nc0.toNat)
    (hbin : (scra[4224 + 21 * mv.toNat + w.toNat]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32)
    (hbv : bv = scra[4224 + 21 * mv.toNat + w.toNat]?.getD 0#32 &&& 0x7FFFFFFF#32)
    (hbv_lt : bv.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hbvv : scra[4224 + 9 * mv.toNat + bv.toNat]?.getD 0#32 = 2#32)
    (hsem : PropWatchSem scr0 scra mv nc0 flit prev w) :
    (w >>> (1 : Nat)).toNat < (scra[fkhNc]?.getD 0#32).toNat ∧
    ∀ k < dk6Sz scra (w >>> (1 : Nat)).toNat,
      ∃ i < (scra[fkhTrlEnd]?.getD 0#32).toNat,
        (scra[4224 + 5 * mv.toNat + i]?.getD 0#32).toNat =
          dk6Lit scra (w >>> (1 : Nat)).toNat k ^^^ 1 := by
  rcases hsem.ex with ⟨chains, pre, suf, hsem⟩
  have hmv_hi := fidK6BufOk_mv_hi hsem.inv.1; rw [hmv_eq] at hmv_hi
  obtain ⟨_, _, _, hw_mem⟩ := propWatchSemWith_cons hmv_eq hmv_hi hnc0_le hw_lt hsem
  have hwinfo := hsem.w_ok.2.2.2.1 flit.toNat hflit w.toNat hw_mem
  have hbi := hwinfo.2.2.2 (by rw [hmv_eq]; exact hbin); rw [hmv_eq, ← hbv] at hbi
  rw [scr_bv32_lshr1_nat]; refine ⟨p_div2_lt hwinfo.1, fun k hk => ?_⟩; rw [hbi.1] at hk
  have htr_f := dk6_val2_on_trail (congrArg BitVec.toNat hmv_eq)
    hsem.inv.2.2.2.2.1 hflit hsem.flit_false
  have htr_b := dk6_val2_on_trail (congrArg BitVec.toNat hmv_eq) hsem.inv.2.2.2.2.1 hbv_lt hbvv
  rcases hbi.2 with ⟨hl0, hl1⟩ | ⟨hl1, hl0⟩ <;> rcases p_lt2_cases hk with rfl | rfl
  · exact hl0.symm ▸ htr_f
  · exact hl1.symm ▸ htr_b
  · exact hl0.symm ▸ htr_b
  · exact hl1.symm ▸ htr_f

public theorem propWatchSem_bin_assign_pre {scr0 scra : List (BitVec 32)}
    {mv nc0 flit prev w bv : BitVec 32}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv) (hnc0_le : nc0.toNat ≤ 4 * mv.toNat)
    (hflit : flit.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hw_lt : w.toNat < 2 * nc0.toNat)
    (hbin : (scra[4224 + 21 * mv.toNat + w.toNat]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32)
    (hbv : bv = scra[4224 + 21 * mv.toNat + w.toNat]?.getD 0#32 &&& 0x7FFFFFFF#32)
    (hbv_lt : bv.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hbvv : scra[4224 + 9 * mv.toNat + bv.toNat]?.getD 0#32 = 0#32)
    (hsem : PropWatchSem scr0 scra mv nc0 flit prev w) :
    DefK6AssignPre scra bv (w >>> (1 : Nat)) := by
  rcases hsem.ex with ⟨chains, pre, suf, hsem⟩
  have hmv_hi := fidK6BufOk_mv_hi hsem.inv.1; rw [hmv_eq] at hmv_hi
  obtain ⟨_, _, _, hw_mem⟩ := propWatchSemWith_cons hmv_eq hmv_hi hnc0_le hw_lt hsem
  have hwinfo := hsem.w_ok.2.2.2.1 flit.toNat hflit w.toNat hw_mem
  have hbi := hwinfo.2.2.2 (by rw [hmv_eq]; exact hbin); rw [hmv_eq, ← hbv] at hbi
  have hcid_ne : (w >>> (1 : Nat)) ≠ 0xFFFFFFFF#32 := fun h => by
    have h1 := congrArg BitVec.toNat h; rw [scr_bv32_lshr1_nat] at h1
    change w.toNat / 2 = 4294967295 at h1
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (p_div2_lt hw_lt) hnc0_le)
      (Nat.le_trans (Nat.mul_le_mul_left 4 hmv_hi) (by decide))) h1
  have hflit_tr := dk6_val2_on_trail (congrArg BitVec.toNat hmv_eq)
    hsem.inv.2.2.2.2.1 hflit hsem.flit_false
  refine ⟨hsem.inv.2.1, hsem.inv.2.2.1, hsem.inv.2.2.2.1, hsem.inv.2.2.2.2.2,
    by simp only [hcid_ne, ite_false]; exact hsem.inv.2.2.2.2.1, hbv_lt,
    by rw [hmv_eq]; exact hbvv,
    Or.inr ⟨hcid_ne, by rw [scr_bv32_lshr1_nat]; exact p_div2_lt hwinfo.1, ?_, ?_⟩⟩
  · rw [scr_bv32_lshr1_nat, hbi.1]
    exact hbi.2.elim (fun h => ⟨1, by decide, h.2.symm⟩) (fun h => ⟨0, by decide, h.2.symm⟩)
  · intro k hk hne; rw [scr_bv32_lshr1_nat] at hk hne ⊢; rw [hbi.1] at hk; rw [hmv_eq]
    rcases hbi.2 with ⟨hl0, hl1⟩ | ⟨hl1, hl0⟩ <;> rcases p_lt2_cases hk with rfl | rfl
    · exact hl0.symm ▸ hflit_tr
    · exact absurd hl1.symm hne
    · exact absurd hl0.symm hne
    · exact hl1.symm ▸ hflit_tr

private theorem bv32_xor_other {l0 l1 fl : BitVec 32} (h : fl = l0 ∨ fl = l1) :
    (l0 ^^^ l1 ^^^ fl = l1 ∧ fl = l0) ∨ (l0 ^^^ l1 ^^^ fl = l0 ∧ fl = l1) :=
  h.elim (fun h => h ▸ Or.inl ⟨by
      rw [BitVec.xor_comm fl l1, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero], rfl⟩)
    (fun h => h ▸ Or.inr ⟨by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero], rfl⟩)

private theorem p_flit_other_pair {scra : List (BitVec 32)} {mv flit other : BitVec 32} {cid : Nat}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hcl : DefK6ClausesOk scra) (hcid_lt : cid < (scra[fkhNc]?.getD 0#32).toNat)
    (hsz2 : 2 ≤ dk6Sz scra cid)
    (hfl_or : flit.toNat = dk6Lit scra cid 0 ∨ flit.toNat = dk6Lit scra cid 1)
    (hoth_eq : other = BitVec.ofNat 32 (dk6Lit scra cid 0) ^^^
      BitVec.ofNat 32 (dk6Lit scra cid 1) ^^^ flit) :
    (other.toNat = dk6Lit scra cid 1 ∧ flit.toNat = dk6Lit scra cid 0) ∨
    (other.toNat = dk6Lit scra cid 0 ∧ flit.toNat = dk6Lit scra cid 1) := by
  have hnv_le := hcl.1; rw [hmv_eq] at hnv_le
  have hl0_32 : dk6Lit scra cid 0 < 2 ^ 32 := Nat.lt_trans (p_lt31_of_lt2nv
    ((hcl.2.2.1 cid hcid_lt).2.1 0 (Nat.lt_of_lt_of_le (by decide) hsz2)) hnv_le hmv_hi) (by decide)
  have hl1_32 : dk6Lit scra cid 1 < 2 ^ 32 := Nat.lt_trans (p_lt31_of_lt2nv
    ((hcl.2.2.1 cid hcid_lt).2.1 1 (Nat.lt_of_lt_of_le (by decide) hsz2)) hnv_le hmv_hi) (by decide)
  have hfl_bv : flit = BitVec.ofNat 32 (dk6Lit scra cid 0) ∨
      flit = BitVec.ofNat 32 (dk6Lit scra cid 1) := by
    rcases hfl_or with h0 | h1
    · exact Or.inl (BitVec.eq_of_toNat_eq
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl0_32]; exact h0))
    · exact Or.inr (BitVec.eq_of_toNat_eq
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl1_32]; exact h1))
  have hp := bv32_xor_other hfl_bv; rw [← hoth_eq] at hp
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl1_32],
      by rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl0_32]⟩
  · exact Or.inr ⟨by rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl0_32],
      by rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl1_32]⟩

private theorem propWatchSem_long_conflict {scr0 scra : List (BitVec 32)}
    {mv nc0 flit prev w other : BitVec 32}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv) (hnc0_le : nc0.toNat ≤ 4 * mv.toNat)
    (hflit : flit.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hw_lt : w.toNat < 2 * nc0.toNat)
    (hoth_eq : other =
      BitVec.ofNat 32 (dk6Lit scra (w.toNat / 2) 0) ^^^
      BitVec.ofNat 32 (dk6Lit scra (w.toNat / 2) 1) ^^^ flit)
    (hother_lt : other.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hov2 : scra[4224 + 9 * mv.toNat + other.toNat]?.getD 0#32 = 2#32)
    (htail : ∀ r, 2 ≤ r → r < dk6Sz scra (w.toNat / 2) →
      scra[4224 + 9 * mv.toNat + dk6Lit scra (w.toNat / 2) r]?.getD 0#32 = 2#32)
    (hsem : PropWatchSem scr0 scra mv nc0 flit prev w) :
    (w >>> (1 : Nat)).toNat < (scra[fkhNc]?.getD 0#32).toNat ∧
    ∀ k < dk6Sz scra (w >>> (1 : Nat)).toNat,
      ∃ i < (scra[fkhTrlEnd]?.getD 0#32).toNat,
        (scra[4224 + 5 * mv.toNat + i]?.getD 0#32).toNat =
          dk6Lit scra (w >>> (1 : Nat)).toNat k ^^^ 1 := by
  rcases hsem.ex with ⟨chains, pre, suf, hsem⟩
  have hmv_hi := fidK6BufOk_mv_hi hsem.inv.1; rw [hmv_eq] at hmv_hi
  obtain ⟨_, _, _, hw_mem⟩ := propWatchSemWith_cons hmv_eq hmv_hi hnc0_le hw_lt hsem
  have hwinfo := hsem.w_ok.2.2.2.1 flit.toNat hflit w.toNat hw_mem
  have hcid_lt := p_div2_lt hwinfo.1
  have hpair := p_flit_other_pair hmv_eq hmv_hi hsem.inv.2.1 hcid_lt hwinfo.2.1 hwinfo.2.2.1 hoth_eq
  rw [scr_bv32_lshr1_nat]; refine ⟨hcid_lt, fun k hk => ?_⟩
  by_cases hk2 : k < 2
  · have htr_f := dk6_val2_on_trail (congrArg BitVec.toNat hmv_eq)
      hsem.inv.2.2.2.2.1 hflit hsem.flit_false
    have htr_o := dk6_val2_on_trail (congrArg BitVec.toNat hmv_eq) hsem.inv.2.2.2.2.1 hother_lt hov2
    rcases hpair with ⟨ho1, hf0⟩ | ⟨ho0, hf1⟩ <;> rcases p_lt2_cases hk2 with rfl | rfl
    · exact hf0.symm ▸ htr_f
    · exact ho1.symm ▸ htr_o
    · exact ho0.symm ▸ htr_o
    · exact hf1.symm ▸ htr_f
  · exact dk6_val2_on_trail (congrArg BitVec.toNat hmv_eq) hsem.inv.2.2.2.2.1
      ((hsem.inv.2.1.2.2.1 (w.toNat / 2) hcid_lt).2.1 k hk) (htail k (Nat.le_of_not_lt hk2) hk)

private theorem propWatchSem_long_assign_pre {scr0 scra : List (BitVec 32)}
    {mv nc0 flit prev w other : BitVec 32}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv) (hnc0_le : nc0.toNat ≤ 4 * mv.toNat)
    (hflit : flit.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hw_lt : w.toNat < 2 * nc0.toNat)
    (hoth_eq : other =
      BitVec.ofNat 32 (dk6Lit scra (w.toNat / 2) 0) ^^^
      BitVec.ofNat 32 (dk6Lit scra (w.toNat / 2) 1) ^^^ flit)
    (hother_lt : other.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hov0 : scra[4224 + 9 * mv.toNat + other.toNat]?.getD 0#32 = 0#32)
    (htail : ∀ r, 2 ≤ r → r < dk6Sz scra (w.toNat / 2) →
      scra[4224 + 9 * mv.toNat + dk6Lit scra (w.toNat / 2) r]?.getD 0#32 = 2#32)
    (hsem : PropWatchSem scr0 scra mv nc0 flit prev w) :
    DefK6AssignPre scra other (w >>> (1 : Nat)) := by
  rcases hsem.ex with ⟨chains, pre, suf, hsem⟩
  have hmv_hi := fidK6BufOk_mv_hi hsem.inv.1; rw [hmv_eq] at hmv_hi
  obtain ⟨_, _, _, hw_mem⟩ := propWatchSemWith_cons hmv_eq hmv_hi hnc0_le hw_lt hsem
  have hwinfo := hsem.w_ok.2.2.2.1 flit.toNat hflit w.toNat hw_mem
  have hcid_lt := p_div2_lt hwinfo.1
  have hpair := p_flit_other_pair hmv_eq hmv_hi hsem.inv.2.1 hcid_lt hwinfo.2.1 hwinfo.2.2.1 hoth_eq
  have hcid_ne : (w >>> (1 : Nat)) ≠ 0xFFFFFFFF#32 := fun h => by
    have h1 := congrArg BitVec.toNat h; rw [scr_bv32_lshr1_nat] at h1
    change w.toNat / 2 = 4294967295 at h1
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (p_div2_lt hw_lt) hnc0_le)
      (Nat.le_trans (Nat.mul_le_mul_left 4 hmv_hi) (by decide))) h1
  have hflit_tr := dk6_val2_on_trail (congrArg BitVec.toNat hmv_eq)
    hsem.inv.2.2.2.2.1 hflit hsem.flit_false
  refine ⟨hsem.inv.2.1, hsem.inv.2.2.1, hsem.inv.2.2.2.1, hsem.inv.2.2.2.2.2,
    by simp only [hcid_ne, ite_false]; exact hsem.inv.2.2.2.2.1, hother_lt,
    by rw [hmv_eq]; exact hov0, Or.inr ⟨hcid_ne, by rw [scr_bv32_lshr1_nat]; exact hcid_lt, ?_, ?_⟩⟩
  · rw [scr_bv32_lshr1_nat]
    exact hpair.elim (fun h => ⟨1, Nat.lt_of_lt_of_le (by decide) hwinfo.2.1, h.1.symm⟩)
      (fun h => ⟨0, Nat.lt_of_lt_of_le (by decide) hwinfo.2.1, h.1.symm⟩)
  · intro k hk hne; rw [scr_bv32_lshr1_nat] at hk hne ⊢; rw [hmv_eq]
    by_cases hk2 : k < 2
    · rcases hpair with ⟨ho1, hf0⟩ | ⟨ho0, hf1⟩ <;> rcases p_lt2_cases hk2 with rfl | rfl
      · exact hf0.symm ▸ hflit_tr
      · exact absurd ho1.symm hne
      · exact absurd ho0.symm hne
      · exact hf1.symm ▸ hflit_tr
    · exact dk6_val2_on_trail (congrArg BitVec.toNat hmv_eq) hsem.inv.2.2.2.2.1
        ((hsem.inv.2.1.2.2.1 (w.toNat / 2) hcid_lt).2.1 k hk) (htail k (Nat.le_of_not_lt hk2) hk)

/-! ## 4. `D7d` Watch-Move & 3-Literal Permutation Soundness -/

private theorem dk6_wchain_unlink {scr scr' : List (BitVec 32)} {mv : Nat}
    {hd : BitVec 32} {pre suf' : List Nat} {w prev : Nat}
    (hpre : pre ≠ []) (hlast : pre.getLast? = some prev) (hnd : (pre ++ w :: suf').Nodup)
    (hprev_nx : scr'[4224 + 13 * mv + prev]?.getD 0xFFFFFFFF#32 =
      scr[4224 + 13 * mv + w]?.getD 0xFFFFFFFF#32)
    (hoth : ∀ u ∈ pre ++ suf', u ≠ prev →
      scr'[4224 + 13 * mv + u]? = scr[4224 + 13 * mv + u]?)
    (hc : DefK6WChain scr mv hd (pre ++ w :: suf')) :
    DefK6WChain scr' mv hd (pre ++ suf') := by
  induction pre generalizing hd with
  | nil => exact absurd rfl hpre
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
      simp only [List.cons_append, List.nil_append] at hc hnd ⊢
      cases hc with
      | @cons _ _ hlt hrest =>
        generalize hnx : scr[4224 + 13 * mv + a]?.getD 0xFFFFFFFF#32 = nx at hrest
        cases hrest with
        | @cons _ _ _ hrest2 =>
          refine .cons hlt ?_; rw [hprev_nx]; have hnd2 := List.nodup_cons.mp hnd
          exact dk6_wchain_congr (fun u hu => hoth u (List.mem_cons_of_mem _ hu)
            (fun heq => hnd2.1 (heq ▸ List.mem_cons_of_mem _ hu))) hrest2
    | cons a2 as2 =>
      simp only [List.cons_append] at hc hnd ⊢
      have hgl : (a :: a2 :: as2).getLast? = (a2 :: as2).getLast? := by simp
      have hnd' := List.nodup_cons.mp hnd
      have ha_ne : a ≠ prev := fun heq => by
        subst heq; rw [hgl] at hlast
        exact hnd'.1 (List.mem_append_left _ (List.mem_of_getLast? hlast))
      cases hc with
      | @cons _ _ hlt hrest =>
        refine .cons hlt ?_; rw [hoth a (List.mem_cons_self ..) ha_ne]
        exact ih (by simp) (hgl ▸ hlast) hnd'.2
          (fun u hu hne => hoth u (List.mem_cons_of_mem _ hu) hne) hrest

private theorem dk6_chains_flatten_unlink :
    ∀ {chains : List (List Nat)} {l : Nat} {pre suf' : List Nat} {w : Nat},
      l < chains.length → chains.flatten.Nodup → chains[l]?.getD [] = pre ++ w :: suf' →
      (chains.set l (pre ++ suf')).flatten.Nodup ∧ w ∉ (chains.set l (pre ++ suf')).flatten
  | [], _, _, _, _, hl, _, _ => absurd hl (by simp)
  | hd :: tl, 0, pre, suf', w, _, hnd, hsp => by
    simp only [List.getElem?_cons_zero, Option.getD_some] at hsp; subst hsp
    simp only [List.set_cons_zero, List.flatten_cons]
    rw [List.flatten_cons, List.nodup_append] at hnd
    have hnd_hd := List.nodup_append.mp hnd.1; have hnd_w := List.nodup_cons.mp hnd_hd.2.1
    refine ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd_hd.1, hnd_w.2,
      fun a ha b hb => hnd_hd.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩, hnd.2.1,
      fun a ha b hb => hnd.2.2 a ((List.mem_append.mp ha).elim (List.mem_append_left _)
        (fun h2 => List.mem_append_right _ (List.mem_cons_of_mem _ h2))) b hb⟩, fun hmem => ?_⟩
    rcases List.mem_append.mp hmem with h1 | h2
    · exact (List.mem_append.mp h1).elim
        (fun hp => hnd_hd.2.2 w hp w (List.mem_cons_self ..) rfl) hnd_w.1
    · exact hnd.2.2 w (List.mem_append_right _ (List.mem_cons_self ..)) w h2 rfl
  | hd :: tl, l + 1, pre, suf', w, hl, hnd, hsp => by
    simp only [List.getElem?_cons_succ] at hsp; simp only [List.set_cons_succ, List.flatten_cons]
    rw [List.flatten_cons, List.nodup_append] at hnd
    have hl' : l < tl.length := by simpa using hl
    obtain ⟨hnd_tl, hnot_tl⟩ := dk6_chains_flatten_unlink hl' hnd.2.1 hsp
    have hsub : ∀ x ∈ (tl.set l (pre ++ suf')).flatten, x ∈ tl.flatten := fun x hx => by
      rcases List.mem_flatten.mp hx with ⟨c, hc, hxc⟩
      rcases List.mem_iff_getElem.mp hc with ⟨j, hj, rfl⟩; rw [List.length_set] at hj
      by_cases hjl : j = l
      · subst hjl; rw [List.getElem_set_self] at hxc
        have hj' : j < tl.length := by simpa [List.length_set] using hj
        have heq : tl[j]'hj' = pre ++ w :: suf' := by
          rwa [List.getElem?_eq_getElem hj', Option.getD_some] at hsp
        exact List.mem_flatten.mpr ⟨tl[j]'hj', List.getElem_mem hj', heq.symm ▸
          (List.mem_append.mp hxc).elim (List.mem_append_left _)
            (fun h2 => List.mem_append_right _ (List.mem_cons_of_mem _ h2))⟩
      · rw [List.getElem_set_ne (Ne.symm hjl)] at hxc
        have hj' : j < tl.length := by simpa [List.length_set] using hj
        exact List.mem_flatten.mpr ⟨tl[j]'hj', List.getElem_mem hj', hxc⟩
    refine ⟨List.nodup_append.mpr ⟨hnd.1, hnd_tl, fun a ha b hb => hnd.2.2 a ha b (hsub b hb)⟩,
      fun hmem => (List.mem_append.mp hmem).elim (fun h1 => ?_) hnot_tl⟩
    have heq : tl[l]'hl' = pre ++ w :: suf' := by
      rwa [List.getElem?_eq_getElem hl', Option.getD_some] at hsp
    exact hnd.2.2 w h1 w (List.mem_flatten.mpr ⟨tl[l]'hl', List.getElem_mem hl', by rw [heq]; simp⟩)
      rfl

private structure D7dClausePermRes (scra scr' : List (BitVec 32))
    (cid : Nat) (other repl : BitVec 32) : Prop where
  buf : FidK6BufOk scr'
  cl : DefK6ClausesOk scr'
  units : DefK6UnitsOk scr'
  trail : DefK6TrailOk scr'
  flags : DefK6FlagsClean scr'
  orig : DefK6OrigPres scra scr'
  sz_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, dk6Sz scr' c = dk6Sz scra c
  lit_oth : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, c ≠ cid →
    ∀ k < dk6Sz scra c, dk6Lit scr' c k = dk6Lit scra c k
  l0 : dk6Lit scr' cid 0 = other.toNat
  l1 : dk6Lit scr' cid 1 = repl.toNat

private theorem p_div2_ne_three {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : a / 2 = b / 2) : a / 2 ≠ c / 2 := fun h2 =>
  (p_eq_or_xor1 h2).elim hac fun ha =>
    (p_eq_or_xor1 (h1.symm.trans h2)).elim hbc fun hb => hab (ha.trans hb.symm)

private theorem d7d_clause_perm_ok {scra scr' : List (BitVec 32)}
    {mv flit other repl ri off sz : BitVec 32} {cid : Nat}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hinv : DefK6Inv scra) (hcid_lt : cid < (scra[fkhNc]?.getD 0#32).toNat)
    (hsz2 : 2 ≤ dk6Sz scra cid)
    (hoff : off = scra[4224 + 29 * mv.toNat + cid]?.getD 0#32)
    (hsz : sz = scra[4224 + 33 * mv.toNat + cid]?.getD 0#32 &&& 0xFFFF#32)
    (hoth_is : (other.toNat = dk6Lit scra cid 1 ∧ flit.toNat = dk6Lit scra cid 0) ∨
      (other.toNat = dk6Lit scra cid 0 ∧ flit.toNat = dk6Lit scra cid 1))
    (hri_ge : 2 ≤ ri.toNat) (hri_lt : ri.toNat < sz.toNat)
    (hrepl_eq : repl = scra[4224 + 47 * mv.toNat + off.toNat + ri.toNat]?.getD 0#32)
    (hlen : scr'.length = scra.length)
    (hpres : ∀ idx < scra.length,
      (idx < 4224 + 11 * mv.toNat ∨
        (4224 + 29 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
        (4224 + 47 * mv.toNat ≤ idx ∧
          idx ≠ 4224 + 47 * mv.toNat + off.toNat ∧
          idx ≠ 4224 + 47 * mv.toNat + off.toNat + 1 ∧
          idx ≠ 4224 + 47 * mv.toNat + off.toNat + ri.toNat)) →
      scr'[idx]? = scra[idx]?)
    (har0 : scr'[4224 + 47 * mv.toNat + off.toNat]?.getD 0#32 = other)
    (har1 : scr'[4224 + 47 * mv.toNat + off.toNat + 1]?.getD 0#32 = repl)
    (harri : scr'[4224 + 47 * mv.toNat + off.toNat + ri.toNat]?.getD 0#32 = flit) :
    D7dClausePermRes scra scr' cid other repl := by
  have _ := hmv_hi; have _ := hri_ge; have hok := hinv.1; have hfit := fidK6BufOk_fit hok
  have hnc_le := hok.2.2.2.2.1; have hnv_le := hinv.2.1.1; have hal_le := hok.2.2.2.2.2.1
  rw [hmv_eq] at hfit hnc_le hnv_le
  have hsz_dk : dk6Sz scra cid = sz.toNat := by dsimp only [dk6Sz, dk6Meta]; rw [hmv_eq, ← hsz]
  have hoff_dk : dk6Off scra cid = off.toNat := by dsimp only [dk6Off]; rw [hmv_eq, ← hoff]
  have hpr_lo : ∀ idx < 4224 + 11 * mv.toNat, scr'[idx]? = scra[idx]? := fun idx hi =>
    hpres idx (Nat.lt_of_lt_of_le hi (Nat.le_trans (p_reg_ge_base 11 47 rfl) hfit)) (Or.inl hi)
  have hmv' := hpr_lo fkhMaxV (p_hdr_lt_base 11 (by decide))
  have hnv' := hpr_lo fkhNv (p_hdr_lt_base 11 (by decide))
  have hnc' := hpr_lo fkhNc (p_hdr_lt_base 11 (by decide))
  have honc' := hpr_lo fkhOrigNc (p_hdr_lt_base 11 (by decide))
  have hal' := hpr_lo fkhAlen (p_hdr_lt_base 11 (by decide))
  have hcl_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat,
      scr'[4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? =
        scra[4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr'[4224 + 33 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? =
        scra[4224 + 33 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr'[4224 + 37 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? =
        scra[4224 + 37 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? := fun c hc => by
    have hc4 := Nat.lt_of_lt_of_le hc hnc_le; rw [hmv_eq]
    exact ⟨hpres _ (p_reg_lt_len 29 4 hc4 hfit rfl)
        (Or.inr (Or.inl ⟨p_reg_ge_base 29 29 rfl, p_reg_lt_base 29 4 45 hc4 rfl⟩)),
      hpres _ (p_reg_lt_len 33 4 hc4 hfit rfl)
        (Or.inr (Or.inl ⟨p_reg_ge_base 29 33 rfl, p_reg_lt_base 33 4 45 hc4 rfl⟩)),
      hpres _ (p_reg_lt_len 37 4 hc4 hfit rfl)
        (Or.inr (Or.inl ⟨p_reg_ge_base 29 37 rfl, p_reg_lt_base 37 4 45 hc4 rfl⟩))⟩
  have hsz_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, dk6Sz scr' c = dk6Sz scra c := fun c hc => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv', (hcl_eq c hc).2.1]
  have hoff_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, dk6Off scr' c = dk6Off scra c :=
    fun c hc => by dsimp only [dk6Off]; rw [hmv', (hcl_eq c hc).1]
  have hbuf' : FidK6BufOk scr' :=
    fidK6BufOk_of_pres hok hlen hmv' hnc' hal' (hpr_lo fkhAcap (p_hdr_lt_base 11 (by decide)))
      fun c hc => ⟨(hcl_eq c hc).1, by rw [(hcl_eq c hc).2.1], by rw [(hcl_eq c hc).2.1],
        (hcl_eq c hc).2.2⟩
  have hrepl_dk : repl.toNat = dk6Lit scra cid ri.toNat := by
    dsimp only [dk6Lit]; rw [hmv_eq, hoff_dk, ← hrepl_eq]
  have hpr_ar : ∀ x, x < (scra[fkhAlen]?.getD 0#32).toNat →
      x ≠ off.toNat → x ≠ off.toNat + 1 → x ≠ off.toNat + ri.toNat →
      scr'[4224 + 47 * mv.toNat + x]? = scra[4224 + 47 * mv.toNat + x]? :=
    fun x hx h0 h1 hri => hpres _ (p_ar_lt_len (Nat.lt_of_lt_of_le hx hal_le) hfit)
      (Or.inr (Or.inr ⟨Nat.le_add_right _ _, p_same_ne h0,
        Nat.add_assoc (4224 + 47 * mv.toNat) off.toNat 1 ▸ p_same_ne h1,
        Nat.add_assoc (4224 + 47 * mv.toNat) off.toNat ri.toNat ▸ p_same_ne hri⟩))
  have hge_sz_ne : ∀ {x}, off.toNat + sz.toNat ≤ x →
      x ≠ off.toNat ∧ x ≠ off.toNat + 1 ∧ x ≠ off.toNat + ri.toNat := fun h1 =>
    have hsz2' : 2 ≤ sz.toNat := hsz_dk ▸ hsz2
    ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le
      (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide) hsz2')) h1),
     Nat.ne_of_gt (Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide) hsz2') _) h1),
     Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hri_lt _) h1)⟩
  have hdisj_c : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, c ≠ cid →
      ∀ x, dk6Off scra c ≤ x → x < dk6End scra c →
        x ≠ off.toNat ∧ x ≠ off.toNat + 1 ∧ x ≠ off.toNat + ri.toNat := fun c hc hne x hlo hhi => by
    have hnd := hinv.2.1.2.2.2
    have hle_end : off.toNat + sz.toNat ≤ dk6End scra cid := by
      dsimp only [dk6End]; rw [hoff_dk, hsz_dk]; split
      · exact Nat.le_add_right _ _
      · exact Nat.le_refl _
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : x < off.toNat := Nat.lt_of_lt_of_le hhi (hoff_dk ▸ hnd c cid hlt hcid_lt)
      exact ⟨Nat.ne_of_lt h1, Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)),
        Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _))⟩
    · exact hge_sz_ne (Nat.le_trans hle_end (Nat.le_trans (hnd cid c hgt hc) hlo))
  have hlit_other_c : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, c ≠ cid →
      ∀ k < dk6Sz scra c, dk6Lit scr' c k = dk6Lit scra c k := fun c hc hne k hk => by
    have hdj := hdisj_c c hc hne (dk6Off scra c + k) (Nat.le_add_right _ _)
      (p_off_add_lt_of_end (Nat.le_refl _) hk)
    dsimp only [dk6Lit]; rw [hmv', hmv_eq, hoff_eq c hc, Nat.add_assoc]
    rw [hpr_ar _ (p_off_add_lt_of_end (hinv.2.1.2.2.1 c hc).1 hk) hdj.1 hdj.2.1 hdj.2.2]
  have hant_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, dk6IsLrn scra c →
      ∀ j < dk6Aux scra c, dk6Ant scr' c j = dk6Ant scra c j := fun c hc hlrn j hj => by
    have hfit_j := p_off_sz_add_lt_of_end (hinv.2.1.2.2.1 c hc).1 hlrn hj
    dsimp only [dk6Ant]; rw [hmv', hmv_eq, hoff_eq c hc, hsz_eq c hc, Nat.add_assoc, Nat.add_assoc]
    by_cases hceq : c = cid
    · subst hceq; rw [hoff_dk, hsz_dk] at hfit_j ⊢
      have hdj := hge_sz_ne (Nat.add_assoc _ _ _ ▸ Nat.le_add_right (off.toNat + sz.toNat) j)
      rw [hpr_ar _ (Nat.add_assoc _ _ _ ▸ hfit_j) hdj.1 hdj.2.1 hdj.2.2]
    · have hdj := hdisj_c c hc hceq (dk6Off scra c + dk6Sz scra c + j)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
        (p_off_sz_add_lt_of_end (Nat.le_refl _) hlrn hj)
      rw [hpr_ar _ (Nat.add_assoc _ _ _ ▸ hfit_j) (Nat.add_assoc _ _ _ ▸ hdj.1)
        (Nat.add_assoc _ _ _ ▸ hdj.2.1) (Nat.add_assoc _ _ _ ▸ hdj.2.2)]
  have hcid_l0 : dk6Lit scr' cid 0 = other.toNat := by
    dsimp only [dk6Lit]; rw [hmv', hmv_eq, hoff_eq _ hcid_lt, hoff_dk, Nat.add_zero, har0]
  have hcid_l1 : dk6Lit scr' cid 1 = repl.toNat := by
    dsimp only [dk6Lit]; rw [hmv', hmv_eq, hoff_eq _ hcid_lt, hoff_dk, har1]
  have hcid_lri : dk6Lit scr' cid ri.toNat = flit.toNat := by
    dsimp only [dk6Lit]; rw [hmv', hmv_eq, hoff_eq _ hcid_lt, hoff_dk, harri]
  have hcid_loth : ∀ k < dk6Sz scra cid, k ≠ 0 → k ≠ 1 → k ≠ ri.toNat →
      dk6Lit scr' cid k = dk6Lit scra cid k := fun k hk h0 h1 hri => by
    have hfit_k := hoff_dk ▸ p_off_add_lt_of_end (hinv.2.1.2.2.1 cid hcid_lt).1 hk
    dsimp only [dk6Lit]; rw [hmv', hmv_eq, hoff_eq _ hcid_lt, hoff_dk, Nat.add_assoc]
    rw [hpr_ar _ hfit_k (fun h => h0 (Nat.add_left_cancel (h.trans (Nat.add_zero _).symm)))
      (p_same_ne h1) (p_same_ne hri)]
  have h0s := Nat.lt_of_lt_of_le (by decide : 0 < 2) hsz2
  have h1s := Nat.lt_of_lt_of_le (by decide : 1 < 2) hsz2
  have hcid_perm_fwd : ∀ k < dk6Sz scra cid,
      ∃ k' < dk6Sz scr' cid, dk6Lit scr' cid k' = dk6Lit scra cid k := by
    intro k hk; rw [hsz_eq _ hcid_lt]
    by_cases h0 : k = 0
    · subst h0; exact hoth_is.elim (fun h => ⟨ri.toNat, hsz_dk.symm ▸ hri_lt, hcid_lri.trans h.2⟩)
        (fun h => ⟨0, h0s, hcid_l0.trans h.1⟩)
    · by_cases h1 : k = 1
      · subst h1; exact hoth_is.elim (fun h => ⟨0, h0s, hcid_l0.trans h.1⟩)
          (fun h => ⟨ri.toNat, hsz_dk.symm ▸ hri_lt, hcid_lri.trans h.2⟩)
      · by_cases hri : k = ri.toNat
        · subst hri; exact ⟨1, h1s, hcid_l1.trans hrepl_dk⟩
        · exact ⟨k, hk, hcid_loth k hk h0 h1 hri⟩
  have hcid_perm_bwd : ∀ k' < dk6Sz scr' cid,
      ∃ k < dk6Sz scra cid, dk6Lit scra cid k = dk6Lit scr' cid k' := by
    intro k' hk'; rw [hsz_eq _ hcid_lt] at hk'
    by_cases h0 : k' = 0
    · subst h0; rw [hcid_l0]
      exact hoth_is.elim (fun h => ⟨1, h1s, h.1.symm⟩) (fun h => ⟨0, h0s, h.1.symm⟩)
    · by_cases h1 : k' = 1
      · subst h1; rw [hcid_l1]; exact ⟨ri.toNat, hsz_dk.symm ▸ hri_lt, hrepl_dk.symm⟩
      · by_cases hri : k' = ri.toNat
        · subst hri; rw [hcid_lri]
          exact hoth_is.elim (fun h => ⟨0, h0s, h.2.symm⟩) (fun h => ⟨1, h1s, h.2.symm⟩)
        · exact ⟨k', hk', (hcid_loth k' hk' h0 h1 hri).symm⟩
  have hsat_iff : ∀ β c, c < (scra[fkhNc]?.getD 0#32).toNat →
      (dk6Sat β scr' c ↔ dk6Sat β scra c) := fun β c hc => by
    by_cases hceq : c = cid
    · subst hceq
      exact ⟨fun ⟨k', hk', hs⟩ => let ⟨k, hk, heq⟩ := hcid_perm_bwd k' hk'; ⟨k, hk, heq.symm ▸ hs⟩,
        fun ⟨k, hk, hs⟩ => let ⟨k', hk', heq⟩ := hcid_perm_fwd k hk; ⟨k', hk', heq.symm ▸ hs⟩⟩
    · exact ⟨fun ⟨k, hk, hs⟩ => by
        rw [hsz_eq c hc] at hk; rw [hlit_other_c c hc hceq k hk] at hs; exact ⟨k, hk, hs⟩,
        fun ⟨k, hk, hs⟩ => ⟨k, by rw [hsz_eq c hc]; exact hk,
          by rw [hlit_other_c c hc hceq k hk]; exact hs⟩⟩
  have hcl' : DefK6ClausesOk scr' := by
    have hcl0 := hinv.2.1
    have h_end_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, dk6End scr' c = dk6End scra c :=
      fun c hc => by
        have hlrn_iff : dk6IsLrn scr' c ↔ dk6IsLrn scra c := by
          dsimp only [dk6IsLrn, dk6Meta]; rw [hmv', (hcl_eq c hc).2.1]
        have haux_eq : dk6Aux scr' c = dk6Aux scra c := by
          dsimp only [dk6Aux]; rw [hmv', (hcl_eq c hc).2.2]
        dsimp only [dk6End]; rw [hoff_eq c hc, hsz_eq c hc, haux_eq]
        split <;> split
        · rfl
        · exact absurd (hlrn_iff.mp ‹_›) ‹_›
        · exact absurd (hlrn_iff.mpr ‹_›) ‹_›
        · rfl
    refine ⟨by rw [hnv', hmv']; exact hcl0.1, by rw [honc', hnc']; exact hcl0.2.1,
      fun c hc => ?_, fun a b hab hb => by
        rw [hnc'] at hb; rw [h_end_eq a (Nat.lt_trans hab hb), hoff_eq b hb]
        exact hcl0.2.2.2 a b hab hb⟩
    rw [hnc'] at hc; have hc0 := hcl0.2.2.1 c hc
    have hlrn_iff : dk6IsLrn scr' c ↔ dk6IsLrn scra c := by
      dsimp only [dk6IsLrn, dk6Meta]; rw [hmv', (hcl_eq c hc).2.1]
    have haux_eq : dk6Aux scr' c = dk6Aux scra c := by
      dsimp only [dk6Aux]; rw [hmv', (hcl_eq c hc).2.2]
    refine ⟨by rw [h_end_eq c hc, hal']; exact hc0.1, fun k hk => ?_,
      by rw [honc']; exact hc0.2.2.1.trans (not_congr hlrn_iff).symm, fun hlrn => ?_⟩
    · rw [hnv']
      by_cases hceq : c = cid
      · subst hceq; obtain ⟨k0, hk0, heq⟩ := hcid_perm_bwd k hk; rw [← heq]; exact hc0.2.1 k0 hk0
      · rw [hsz_eq c hc] at hk; rw [hlit_other_c c hc hceq k hk]; exact hc0.2.1 k hk
    · have hlrn0 := hlrn_iff.mp hlrn; have hlr := hc0.2.2.2 hlrn0
      refine ⟨fun j hj => by rw [haux_eq] at hj; rw [hant_eq c hc hlrn0 j hj]; exact hlr.1 j hj,
        fun β hant => (hsat_iff β c hc).mpr (hlr.2 β fun j hj => by
          have h1 := hant j (by rw [haux_eq]; exact hj); rw [hant_eq c hc hlrn0 j hj] at h1
          exact (hsat_iff β _ (Nat.lt_trans (hlr.1 j hj) hc)).mp h1)⟩
  have hu' : DefK6UnitsOk scr' := dk6_units_congr hmv' (by rw [hnc']; exact Nat.le_refl _)
    (hpr_lo fkhNunits (p_hdr_lt_base 11 (by decide))) (fun ui hui => by
      have h1 := hinv.2.2.1.1; rw [hmv_eq] at h1 ⊢; have hu2 := Nat.lt_of_lt_of_le hui h1
      exact hpres _ (p_reg_lt_len 41 2 hu2 hfit rfl)
        (Or.inr (Or.inl ⟨p_reg_ge_base 29 41 rfl, p_reg_lt_base 41 2 45 hu2 rfl⟩)))
    (fun c hc => by rw [(hcl_eq c hc).2.1]) hinv.2.2.1
  have htr' : DefK6TrailOk scr' := dk6_trail_congr hmv' hnv' (by rw [hnc']; exact Nat.le_refl _)
    (hpr_lo fkhLvl (p_hdr_lt_base 11 (by decide))) (hpr_lo fkhTrlEnd (p_hdr_lt_base 11 (by decide)))
    (hpr_lo fkhIncons (p_hdr_lt_base 11 (by decide)))
    (fun v hv => by
      have hvm := Nat.lt_of_lt_of_le hv hnv_le; rw [hmv_eq]
      exact ⟨hpr_lo _ (Nat.add_zero _ ▸ p_reg0_lt_reg 11 (y := 0) hvm rfl),
        hpr_lo _ (Nat.add_zero _ ▸ p_reg1_lt_reg 11 (y := 0) hvm rfl)⟩)
    (fun i hi => by rw [hmv_eq]; exact hpr_lo _ (p_reg_lt_base 5 1 11
      (p_mul1 (Nat.lt_of_lt_of_le hi (Nat.le_trans hinv.2.2.2.2.1.1 hnv_le))) rfl))
    (fun l hl => by rw [hmv_eq]; exact hpr_lo _ (p_reg_lt_base 9 2 11
      (Nat.lt_of_lt_of_le hl (p_mul2_le hnv_le)) rfl))
    (fun c hc => ⟨hsz_eq c hc,
      fun j hj => by
        by_cases hceq : c = cid
        · subst hceq; obtain ⟨k, hk, heq⟩ := hcid_perm_bwd j (by rw [hsz_eq _ hcid_lt]; exact hj)
          exact ⟨k, hk, heq.symm⟩
        · exact ⟨j, hj, hlit_other_c c hc hceq j hj⟩,
      fun l ⟨m, hm, hlm⟩ => by
        by_cases hceq : c = cid
        · subst hceq; obtain ⟨k', hk', heq⟩ := hcid_perm_fwd m hm; exact ⟨k', hk', heq.trans hlm⟩
        · exact ⟨m, by rw [hsz_eq c hc]; exact hm,
            by rw [hlit_other_c c hc hceq m hm]; exact hlm⟩⟩) hinv.2.2.2.2.1
  have hfl' := dk6_flagsClean_congr hmv' hnv' (fun v hv => by
    rw [hmv_eq, hpr_lo _ (p_reg_lt_base 6 1 11 (p_mul1 (Nat.lt_of_lt_of_le hv hnv_le)) rfl)])
    hinv.2.2.2.2.2
  have horig_ab : DefK6OrigPres scra scr' := ⟨honc', hmv', fun c hc => by
    have hcc := Nat.lt_of_lt_of_le hc hinv.2.1.2.1
    refine ⟨by dsimp only [dk6Aux]; rw [hmv', (hcl_eq c hcc).2.2], hsz_eq c hcc, fun k hk => ?_⟩
    by_cases hceq : c = cid
    · subst hceq; exact hcid_perm_fwd k hk
    · exact ⟨k, by rw [hsz_eq c hcc]; exact hk, hlit_other_c c hcc hceq k hk⟩⟩
  exact ⟨hbuf', hcl', hu', htr', hfl', horig_ab, hsz_eq, hlit_other_c, hcid_l0, hcid_l1⟩

private theorem propWatchSem_d7d_replace {scr0 scra scr' : List (BitVec 32)}
    {mv nc0 flit prev w nxt other repl ri off sz : BitVec 32}
    (hmv_eq : scra[fkhMaxV]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hnc0_le : nc0.toNat ≤ 4 * mv.toNat)
    (hflit : flit.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hw_lt : w.toNat < 2 * nc0.toNat)
    (hnxt : nxt = scra[4224 + 13 * mv.toNat + w.toNat]?.getD 0#32)
    (hoff : off = scra[4224 + 29 * mv.toNat + w.toNat / 2]?.getD 0#32)
    (hsz : sz = scra[4224 + 33 * mv.toNat + w.toNat / 2]?.getD 0#32 &&& 0xFFFF#32)
    (hoth_eq : other = BitVec.ofNat 32 (dk6Lit scra (w.toNat / 2) 0) ^^^
      BitVec.ofNat 32 (dk6Lit scra (w.toNat / 2) 1) ^^^ flit)
    (hother_lt : other.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hri_ge : 2 ≤ ri.toNat) (hri_lt : ri.toNat < sz.toNat)
    (hrepl_eq : repl = scra[4224 + 47 * mv.toNat + off.toNat + ri.toNat]?.getD 0#32)
    (hrepl_lt : repl.toNat < 2 * (scra[fkhNv]?.getD 0#32).toNat)
    (hrepl_nf : scra[4224 + 9 * mv.toNat + repl.toNat]?.getD 0#32 ≠ 2#32)
    (hsem : PropWatchSem scr0 scra mv nc0 flit prev w)
    (hlen : scr'.length = scra.length)
    (hpres : ∀ idx < scra.length,
      (idx < 4224 + 11 * mv.toNat ∨
        (4224 + 29 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
        (4224 + 47 * mv.toNat ≤ idx ∧ idx ≠ 4224 + 47 * mv.toNat + off.toNat ∧
          idx ≠ 4224 + 47 * mv.toNat + off.toNat + 1 ∧
          idx ≠ 4224 + 47 * mv.toNat + off.toNat + ri.toNat)) →
      scr'[idx]? = scra[idx]?)
    (har0 : scr'[4224 + 47 * mv.toNat + off.toNat]?.getD 0#32 = other)
    (har1 : scr'[4224 + 47 * mv.toNat + off.toNat + 1]?.getD 0#32 = repl)
    (harri : scr'[4224 + 47 * mv.toNat + off.toNat + ri.toNat]?.getD 0#32 = flit)
    (hwhead_eq : ∀ l < 2 * (scra[fkhNv]?.getD 0#32).toNat,
      if l = repl.toNat then
        if 8 * mv.toNat ≤ (scra[4224 + 45 * mv.toNat + repl.toNat]?.getD 0#32).toNat then
          scr'[4224 + 11 * mv.toNat + l]?.getD 0xFFFFFFFF#32 = w
        else scr'[4224 + 11 * mv.toNat + l]? = scra[4224 + 11 * mv.toNat + l]?
      else if l = flit.toNat ∧ 2 * nc0.toNat ≤ prev.toNat then
        scr'[4224 + 11 * mv.toNat + l]?.getD 0xFFFFFFFF#32 = nxt
      else scr'[4224 + 11 * mv.toNat + l]? = scra[4224 + 11 * mv.toNat + l]?)
    (hwtail_eq : ∀ l < 2 * (scra[fkhNv]?.getD 0#32).toNat,
      if l = repl.toNat then
        scr'[4224 + 45 * mv.toNat + l]?.getD 0xFFFFFFFF#32 = w
      else if l = flit.toNat ∧ scra[4224 + 45 * mv.toNat + flit.toNat]?.getD 0#32 = w then
        scr'[4224 + 45 * mv.toNat + l]?.getD 0xFFFFFFFF#32 =
          (if 2 * nc0.toNat ≤ prev.toNat then 0xFFFFFFFF#32 else prev)
      else scr'[4224 + 45 * mv.toNat + l]? = scra[4224 + 45 * mv.toNat + l]?)
    (hwnext_eq : ∀ u < 8 * mv.toNat,
      if (scra[4224 + 45 * mv.toNat + repl.toNat]?.getD 0#32).toNat < 8 * mv.toNat ∧
          u = (scra[4224 + 45 * mv.toNat + repl.toNat]?.getD 0#32).toNat then
        scr'[4224 + 13 * mv.toNat + u]?.getD 0xFFFFFFFF#32 = w
      else if u = w.toNat then
        scr'[4224 + 13 * mv.toNat + u]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
      else if prev.toNat < 2 * nc0.toNat ∧ u = prev.toNat then
        scr'[4224 + 13 * mv.toNat + u]?.getD 0xFFFFFFFF#32 = nxt
      else scr'[4224 + 13 * mv.toNat + u]? = scra[4224 + 13 * mv.toNat + u]?)
    (hwblk_eq : ∀ u < 8 * mv.toNat,
      if u = w.toNat then scr'[4224 + 21 * mv.toNat + u]?.getD 0#32 = other
      else scr'[4224 + 21 * mv.toNat + u]? = scra[4224 + 21 * mv.toNat + u]?) :
    PropWatchSem scr0 scr' mv nc0 flit prev nxt := by
  rcases hsem.ex with ⟨chains, pre, suf, hsem⟩
  have hok := hsem.inv.1; have hfit := fidK6BufOk_fit hok
  have hnc_le := hok.2.2.2.2.1; have hnv_le := hsem.inv.2.1.1
  rw [hmv_eq] at hfit hnc_le hnv_le
  have hw8 : w.toNat < 8 * mv.toNat := p_lt_2nc_8mv hw_lt hnc0_le
  obtain ⟨suf', hsuf, hrest, hw_mem⟩ := propWatchSemWith_cons hmv_eq hmv_hi hnc0_le hw_lt hsem
  have hwinfo := hsem.w_ok.2.2.2.1 flit.toNat hflit w.toNat hw_mem
  have hcid_lt := p_div2_lt hwinfo.1
  have hrepl_ne_flit : repl.toNat ≠ flit.toNat := fun heq => hrepl_nf (heq ▸ hsem.flit_false)
  have hsz_dk : dk6Sz scra (w.toNat / 2) = sz.toNat := by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv_eq, ← hsz]
  have hpr_lo : ∀ idx < 4224 + 11 * mv.toNat, scr'[idx]? = scra[idx]? := fun idx hi =>
    hpres idx (Nat.lt_of_lt_of_le hi (Nat.le_trans (p_reg_ge_base 11 47 rfl) hfit)) (Or.inl hi)
  have hmv' := hpr_lo fkhMaxV (p_hdr_lt_base 11 (by decide))
  have hnv' := hpr_lo fkhNv (p_hdr_lt_base 11 (by decide))
  have hnc' := hpr_lo fkhNc (p_hdr_lt_base 11 (by decide))
  have hoth_is :=
    p_flit_other_pair hmv_eq hmv_hi hsem.inv.2.1 hcid_lt hwinfo.2.1 hwinfo.2.2.1 hoth_eq
  have hcp := d7d_clause_perm_ok hmv_eq hmv_hi hsem.inv hcid_lt hwinfo.2.1 hoff hsz hoth_is
    hri_ge hri_lt hrepl_eq hlen hpres har0 har1 harri
  have hsz_eq := hcp.sz_eq; have hlit_other_c := hcp.lit_oth
  have hcid_l0 := hcp.l0; have hcid_l1 := hcp.l1
  have hflit_ch : flit.toNat < chains.length := hsem.w_ok.1.symm ▸ hflit
  have hrepl_ch : repl.toNat < chains.length := hsem.w_ok.1.symm ▸ hrepl_lt
  let chains1 := chains.set flit.toNat (pre ++ suf')
  have ⟨hnd1, hnot_w1⟩ := dk6_chains_flatten_unlink (pre := pre) (suf' := suf') (w := w.toNat)
    hflit_ch hsem.w_ok.2.1 (by rw [hsem.split, hsuf])
  have hrepl_ch1 : repl.toNat < chains1.length := by rw [List.length_set]; exact hrepl_ch
  have hch1_repl : chains1[repl.toNat]?.getD [] = chains[repl.toNat]?.getD [] := by
    dsimp only [chains1]; rw [List.getElem?_set_ne hrepl_ne_flit.symm]
  let chains2 := chains1.set repl.toNat (chains1[repl.toNat]?.getD [] ++ [w.toNat])
  have hnd2 := dk6_chains_flatten_nodup_append hrepl_ch1 hnd1 hnot_w1
  have hch2_len : chains2.length = 2 * (scra[fkhNv]?.getD 0#32).toNat := by
    dsimp only [chains2, chains1]; rw [List.length_set, List.length_set, hsem.w_ok.1]
  have hch2_flit : chains2[flit.toNat]?.getD [] = pre ++ suf' := by
    dsimp only [chains2, chains1]
    rw [List.getElem?_set_ne hrepl_ne_flit, List.getElem?_set_self hflit_ch, Option.getD_some]
  have hch2_repl : chains2[repl.toNat]?.getD [] = chains[repl.toNat]?.getD [] ++ [w.toNat] := by
    dsimp only [chains2]; rw [List.getElem?_set_self hrepl_ch1, Option.getD_some, hch1_repl]
  have hch2_oth : ∀ l, l ≠ flit.toNat → l ≠ repl.toNat →
      chains2[l]?.getD [] = chains[l]?.getD [] := fun l h1 h2 => by
    dsimp only [chains2, chains1]
    rw [List.getElem?_set_ne (Ne.symm h2), List.getElem?_set_ne (Ne.symm h1)]
  have hrepl_info := hsem.w_ok.2.2.1 repl.toNat hrepl_lt; rw [hmv_eq] at hrepl_info
  have hwt_repl_gd : scra[4224 + 45 * mv.toNat + repl.toNat]?.getD 0xFFFFFFFF#32 =
      scra[4224 + 45 * mv.toNat + repl.toNat]?.getD 0#32 := by
    rw [List.getElem?_eq_getElem (p_reg_lt_len 45 2
      (Nat.lt_of_lt_of_le hrepl_lt (p_mul2_le hnv_le)) hfit rfl)]; rfl
  let tr := scra[4224 + 45 * mv.toNat + repl.toNat]?.getD 0#32
  have htr_spec : tr = match (chains[repl.toNat]?.getD []).getLast? with
      | none => 0xFFFFFFFF#32 | some t => BitVec.ofNat 32 t := by
    dsimp only [tr]; rw [← hwt_repl_gd]; exact hrepl_info.2
  have h8mv_lt_max : 8 * mv.toNat < 4294967295 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hmv_hi) (by decide)
  have htr_mem_repl : tr.toNat < 8 * mv.toNat → tr.toNat ∈ chains[repl.toNat]?.getD [] := by
    intro htr_lt
    cases hgl : (chains[repl.toNat]?.getD []).getLast? with
    | none =>
      rw [hgl] at htr_spec; rw [htr_spec] at htr_lt; change 4294967295 < 8 * mv.toNat at htr_lt
      exact absurd (Nat.lt_trans htr_lt h8mv_lt_max) (Nat.lt_irrefl _)
    | some t =>
      have ht_mem := List.mem_of_getLast? hgl
      have ht8 := p_lt_2nc_8mv (hsem.w_ok.2.2.2.1 repl.toNat hrepl_lt t ht_mem).1 hnc_le
      rw [hgl] at htr_spec
      rw [htr_spec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (p_lt32_of_lt8mv ht8 hmv_hi)]; exact ht_mem
  have htr_not_flit : tr.toNat < 8 * mv.toNat →
      ∀ u ∈ chains[flit.toNat]?.getD [], u ≠ tr.toNat := fun htr_lt u hu heq =>
    dk6_chains_disjoint_at hrepl_ch hflit_ch hrepl_ne_flit hsem.w_ok.2.1
      (htr_mem_repl htr_lt) (heq ▸ hu)
  have htr_ne_w : tr.toNat < 8 * mv.toNat → tr.toNat ≠ w.toNat :=
    fun hlt heq => htr_not_flit hlt w.toNat hw_mem heq.symm
  have hprev_in_flit : prev.toNat < 2 * nc0.toNat → prev.toNat ∈ pre := fun hplt =>
    hsem.prev_ok.elim (fun ⟨_, hge⟩ => absurd hplt (Nat.not_lt_of_ge hge))
      (fun ⟨_, hgl, _⟩ => List.mem_of_getLast? hgl)
  have hflit_nd : (pre ++ w.toNat :: suf').Nodup := by
    rw [← hsuf, ← hsem.split]; exact dk6_chains_nodup_at hflit_ch hsem.w_ok.2.1
  have hprev_ne_w : prev.toNat < 2 * nc0.toNat → prev.toNat ≠ w.toNat := fun hplt heq =>
    (List.nodup_append.mp hflit_nd).2.2 prev.toNat (hprev_in_flit hplt) w.toNat
      (List.mem_cons_self ..) heq
  have hprev_not_repl : prev.toNat < 2 * nc0.toNat →
      ∀ u ∈ chains[repl.toNat]?.getD [], u ≠ prev.toNat := fun hplt u hu heq =>
    dk6_chains_disjoint_at hrepl_ch hflit_ch hrepl_ne_flit hsem.w_ok.2.1 hu
      (by rw [hsem.split, hsuf]; exact List.mem_append_left _ (heq ▸ hprev_in_flit hplt))
  have hoth_nobin := p_bv32_msb_zero (p_lt31_of_lt2nv hother_lt hnv_le hmv_hi)
  have hw_ok' : DefK6WatchesOkWith scr' chains2 := by
    have hmem2_old : ∀ {li u}, li < 2 * (scra[fkhNv]?.getD 0#32).toNat →
        u ∈ chains2[li]?.getD [] → u ≠ w.toNat → u ∈ chains[li]?.getD [] :=
      fun {li u} _ hu huw => by
        by_cases hlr : li = repl.toNat
        · subst hlr; rw [hch2_repl] at hu
          exact (List.mem_append.mp hu).elim id fun h2 => absurd (List.mem_singleton.mp h2) huw
        · by_cases hlf : li = flit.toNat
          · subst hlf; rw [hch2_flit] at hu; rw [hsem.split, hsuf]
            exact (List.mem_append.mp hu).elim (List.mem_append_left _)
              (fun h2 => List.mem_append_right _ (List.mem_cons_of_mem _ h2))
          · rwa [hch2_oth li hlf hlr] at hu
    have hother_of_pair : ∀ {li u}, li < 2 * (scra[fkhNv]?.getD 0#32).toNat →
        u ∈ chains[li]?.getD [] → u ≠ w.toNat → u / 2 = w.toNat / 2 → li = other.toNat :=
      fun {li u} hli hu huw hdiv => by
        have hp := hsem.w_ok.2.2.2.2 flit.toNat hflit li hli w.toNat hw_mem u hu huw.symm hdiv.symm
        rcases hoth_is with ⟨ho1, hf0⟩ | ⟨ho0, hf1⟩ <;> rcases hp with ⟨h0, h1⟩ | ⟨h1, h0⟩
        · rw [h1, ← ho1]
        · rw [h0, ← hf0, h1, ← ho1]
        · rw [h1, ← hf1, h0, ← ho0]
        · rw [h0, ← ho0]
    refine ⟨by rw [hnv']; exact hch2_len, hnd2, fun l hl => ?_, fun l hl u hu => ?_,
      fun l1 hl1 l2 hl2 w1 hw1 w2 hw2 hne hdiv => ?_⟩
    · rw [hnv'] at hl; rw [hmv', hmv_eq]
      have hwh := hwhead_eq l hl; have hwt := hwtail_eq l hl
      by_cases hlr : l = repl.toNat
      · subst hlr; rw [hch2_repl]; simp only [ite_true] at hwh hwt
        refine ⟨?_, by rw [hwt]; simp⟩
        cases hch_r : chains[repl.toNat]?.getD [] with
        | nil =>
          rw [hch_r] at htr_spec
          have hge : 8 * mv.toNat ≤ tr.toNat := by rw [htr_spec]; exact Nat.le_of_lt h8mv_lt_max
          dsimp only [tr] at hge; simp only [hge, ite_true] at hwh; rw [hwh]
          simp only [List.nil_append]
          have hw_bv : w = BitVec.ofNat 32 w.toNat :=
            BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt])
          have hch_w : DefK6WChain scr' mv.toNat (BitVec.ofNat 32 w.toNat) [w.toNat] := by
            refine DefK6WChain.cons hw8 ?_; have hwn_w := hwnext_eq w.toNat hw8
            have hnot_tr : ¬ (tr.toNat < 8 * mv.toNat ∧ w.toNat = tr.toNat) :=
              fun ⟨hlt, _⟩ => Nat.not_lt_of_ge hge hlt
            dsimp only [tr] at hnot_tr; simp only [hnot_tr, ite_false, ite_true] at hwn_w
            rw [hwn_w]; exact .nil
          rwa [← hw_bv] at hch_w
        | cons r0 rs =>
          rw [hch_r] at htr_spec hrepl_info
          cases hgl : (r0 :: rs).getLast? with
          | none => simp at hgl
          | some t =>
            rw [hgl] at htr_spec
            have ht_mem : t ∈ chains[repl.toNat]?.getD [] := hch_r.symm ▸ List.mem_of_getLast? hgl
            have ht8 := p_lt_2nc_8mv (hsem.w_ok.2.2.2.1 repl.toNat hrepl_lt t ht_mem).1 hnc_le
            have htr_eq : tr.toNat = t := by
              rw [htr_spec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (p_lt32_of_lt8mv ht8 hmv_hi)]
            have hlt_tr : ¬ 8 * mv.toNat ≤ tr.toNat := Nat.not_le_of_lt (htr_eq.symm ▸ ht8)
            dsimp only [tr] at hlt_tr; simp only [hlt_tr, ite_false] at hwh; rw [hwh]
            refine dk6_wchain_append (w := w.toNat) hw8
              (by rw [← hch_r]; exact dk6_chains_nodup_at hrepl_ch hsem.w_ok.2.1)
              (fun hm => dk6_chains_disjoint_at hrepl_ch hflit_ch hrepl_ne_flit hsem.w_ok.2.1
                (hch_r ▸ hm) hw_mem)
              (by have h1 := hwnext_eq w.toNat hw8
                  have hnot_tr : ¬ (tr.toNat < 8 * mv.toNat ∧ w.toNat = tr.toNat) :=
                    fun ⟨hlt, heq⟩ => htr_ne_w hlt heq.symm
                  dsimp only [tr] at hnot_tr
                  simp only [hnot_tr, ite_false, ite_true] at h1; exact h1)
              (fun t' ht' => by
                rw [hgl, Option.some.injEq] at ht'; subst ht'
                have h1 := hwnext_eq t ht8; dsimp only [tr] at htr_eq
                simp only [htr_eq, ht8, and_self, ite_true] at h1; rw [h1]
                exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt]))
              (fun u hu hne_gl => by
                have hu8 := p_lt_2nc_8mv
                  (hsem.w_ok.2.2.2.1 repl.toNat hrepl_lt u (hch_r ▸ hu)).1 hnc_le
                have huw : u ≠ w.toNat := fun heq =>
                  dk6_chains_disjoint_at hrepl_ch hflit_ch hrepl_ne_flit hsem.w_ok.2.1
                    (hch_r ▸ hu) (heq ▸ hw_mem)
                have hut : u ≠ tr.toNat := fun heq => hne_gl (by rw [hgl, ← htr_eq, heq])
                have hup : ¬ (prev.toNat < 2 * nc0.toNat ∧ u = prev.toNat) :=
                  fun ⟨hplt, heq⟩ => hprev_not_repl hplt u (hch_r ▸ hu) heq
                have h1 := hwnext_eq u hu8; dsimp only [tr] at hut
                simp only [huw, hut, and_false, hup, ite_false] at h1; exact h1)
              hrepl_info.1 (by simp)
      · by_cases hlf : l = flit.toNat
        · subst hlf; rw [hch2_flit]; simp only [hrepl_ne_flit.symm, ite_false] at hwh hwt
          have hflit_info := hsem.w_ok.2.2.1 flit.toNat hflit; rw [hmv_eq] at hflit_info
          have hwt_flit_gd : scra[4224 + 45 * mv.toNat + flit.toNat]?.getD 0xFFFFFFFF#32 =
              scra[4224 + 45 * mv.toNat + flit.toNat]?.getD 0#32 := by
            rw [List.getElem?_eq_getElem (p_reg_lt_len 45 2
              (Nat.lt_of_lt_of_le hflit (p_mul2_le hnv_le)) hfit rfl)]; rfl
          have hwn_not_tr_w : ∀ u ∈ pre ++ suf', (prev.toNat < 2 * nc0.toNat → u ≠ prev.toNat) →
              scr'[4224 + 13 * mv.toNat + u]? = scra[4224 + 13 * mv.toNat + u]? :=
            fun u hu hne_p => by
              have hu_mem : u ∈ chains[flit.toNat]?.getD [] := by
                rw [hsem.split, hsuf]; exact (List.mem_append.mp hu).elim (List.mem_append_left _)
                  (fun h2 => List.mem_append_right _ (List.mem_cons_of_mem _ h2))
              have hu8 := p_lt_2nc_8mv (hsem.w_ok.2.2.2.1 flit.toNat hflit u hu_mem).1 hnc_le
              have huw : u ≠ w.toNat := fun heq => by
                subst heq; exact (List.mem_append.mp hu).elim
                  (fun h1 => (List.nodup_append.mp hflit_nd).2.2 _ h1 _ (List.mem_cons_self ..) rfl)
                  (List.nodup_cons.mp (List.nodup_append.mp hflit_nd).2.1).1
              have hut : ¬ (tr.toNat < 8 * mv.toNat ∧ u = tr.toNat) :=
                fun ⟨hlt, heq⟩ => htr_not_flit hlt u hu_mem heq
              have hup : ¬ (prev.toNat < 2 * nc0.toNat ∧ u = prev.toNat) :=
                fun ⟨hlt, heq⟩ => hne_p hlt heq
              have h1 := hwnext_eq u hu8; dsimp only [tr] at hut
              simp only [huw, hut, hup, ite_false] at h1; exact h1
          refine ⟨?_, ?_⟩
          · rcases hsem.prev_ok with ⟨hpre_nil, hge⟩ | ⟨hpre_ne, hgl, hplt⟩
            · subst hpre_nil; simp only [List.nil_append]
              simp only [true_and, hge, ite_true] at hwh
              rw [hwh]; exact dk6_wchain_congr (fun u hu => hwn_not_tr_w u (by simp [hu])
                (fun hlt => absurd hlt (Nat.not_lt_of_ge hge))) (hnxt ▸ hrest)
            · simp only [true_and, Nat.not_le_of_lt hplt, ite_false] at hwh; rw [hwh]
              refine dk6_wchain_unlink hpre_ne hgl hflit_nd ?_
                (fun u hu hne_p => hwn_not_tr_w u hu (fun _ => hne_p))
                (by rw [← hsuf, ← hsem.split]; exact hflit_info.1)
              have h1 := hwnext_eq prev.toNat (p_lt_2nc_8mv hplt hnc0_le)
              have hpw := hprev_ne_w hplt
              have hpt : ¬ (tr.toNat < 8 * mv.toNat ∧ prev.toNat = tr.toNat) := fun ⟨hlt, heq⟩ =>
                htr_not_flit hlt prev.toNat
                  (by rw [hsem.split, hsuf]
                      exact List.mem_append_left _ (List.mem_of_getLast? hgl)) heq
              dsimp only [tr] at hpt
              simp only [hpw, hpt, hplt, and_self, ite_false, ite_true] at h1
              rw [h1, hnxt, List.getElem?_eq_getElem (p_reg_lt_len 13 8 hw8 hfit rfl)]; rfl
          · cases hsuf_c : suf' with
            | nil =>
              have hgl_old : (chains[flit.toNat]?.getD []).getLast? = some w.toNat := by
                rw [hsem.split, hsuf, hsuf_c]; simp
              have hwt_old : scra[4224 + 45 * mv.toNat + flit.toNat]?.getD 0#32 = w := by
                rw [← hwt_flit_gd, hflit_info.2, hgl_old]
                exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.isLt])
              simp only [true_and, hwt_old, ite_true] at hwt; rw [hwt]
              rcases hsem.prev_ok with ⟨hpre_nil, hge⟩ | ⟨_, hgl, hplt⟩
              · subst hpre_nil; simp [hge]
              · simp only [Nat.not_le_of_lt hplt, ite_false, List.append_nil, hgl]
                exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt prev.isLt])
            | cons s0 ss =>
              have hgl_old : (chains[flit.toNat]?.getD []).getLast? = (s0 :: ss).getLast? := by
                rw [hsem.split, hsuf, hsuf_c, List.getLast?_append, List.getLast?_cons_cons]
                cases h : (s0 :: ss).getLast? <;> simp at h ⊢
              have hgl_new : (pre ++ s0 :: ss).getLast? = (s0 :: ss).getLast? := by
                rw [List.getLast?_append]; cases h : (s0 :: ss).getLast? <;> simp at h ⊢
              cases hgl_s : (s0 :: ss).getLast? with
              | none => simp at hgl_s
              | some t =>
                have ht_mem := List.mem_of_getLast? hgl_s
                have ht_ne_w : t ≠ w.toNat := fun heq =>
                  (List.nodup_cons.mp (List.nodup_append.mp hflit_nd).2.1).1 (hsuf_c ▸ heq ▸ ht_mem)
                have ht8 := p_lt_2nc_8mv (hsem.w_ok.2.2.2.1 flit.toNat hflit t
                  (by rw [hsem.split, hsuf, hsuf_c]; simp [ht_mem])).1 hnc_le
                have hwt_ne : scra[4224 + 45 * mv.toNat + flit.toNat]?.getD 0#32 ≠ w :=
                  fun heq => by
                    rw [← hwt_flit_gd, hflit_info.2, hgl_old, hgl_s] at heq
                    have h1 := congrArg BitVec.toNat heq
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (p_lt32_of_lt8mv ht8 hmv_hi)] at h1
                    exact ht_ne_w h1
                simp only [true_and, hwt_ne, ite_false] at hwt
                rw [hwt, hflit_info.2, hgl_old, hgl_new]
        · rw [hch2_oth l hlf hlr]; simp only [hlr, hlf, false_and, ite_false] at hwh hwt
          have hl_info := hsem.w_ok.2.2.1 l hl; rw [hmv_eq] at hl_info
          have hl_ch : l < chains.length := hsem.w_ok.1.symm ▸ hl
          refine ⟨dk6_wchain_congr (fun u hu => ?_) (by rw [hwh]; exact hl_info.1),
            by rw [hwt]; exact hl_info.2⟩
          have hu8 := p_lt_2nc_8mv (hsem.w_ok.2.2.2.1 l hl u hu).1 hnc_le
          have huw : u ≠ w.toNat := fun heq =>
            dk6_chains_disjoint_at hl_ch hflit_ch hlf hsem.w_ok.2.1 hu (heq ▸ hw_mem)
          have hut : ¬ (tr.toNat < 8 * mv.toNat ∧ u = tr.toNat) := fun ⟨hlt, heq⟩ =>
            dk6_chains_disjoint_at hl_ch hrepl_ch hlr hsem.w_ok.2.1 hu (heq.symm ▸ htr_mem_repl hlt)
          have hup : ¬ (prev.toNat < 2 * nc0.toNat ∧ u = prev.toNat) := fun ⟨hplt, heq⟩ =>
            dk6_chains_disjoint_at hl_ch hflit_ch hlf hsem.w_ok.2.1 hu
              (by rw [hsem.split, hsuf]; exact List.mem_append_left _ (heq ▸ hprev_in_flit hplt))
          have h1 := hwnext_eq u hu8; dsimp only [tr] at hut
          simp only [huw, hut, hup, ite_false] at h1; exact h1
    · rw [hnv'] at hl; rw [hnc']
      by_cases huw : u = w.toNat
      · subst huw
        have hlr : l = repl.toNat := Classical.byContradiction fun hne =>
          dk6_chains_disjoint_at (hch2_len.symm ▸ hl) (hch2_len.symm ▸ hrepl_lt)
            hne hnd2 hu (by rw [hch2_repl]; simp)
        subst hlr; have hwb := hwblk_eq w.toNat hw8; simp only [ite_true] at hwb
        refine ⟨hwinfo.1, by rw [hsz_eq _ hcid_lt]; exact hwinfo.2.1, Or.inr hcid_l1.symm,
          fun hbin => by rw [hmv', hmv_eq, hwb] at hbin; exact absurd hoth_nobin hbin⟩
      · have hu_old := hmem2_old hl hu huw; have hu0 := hsem.w_ok.2.2.2.1 l hl u hu_old
        have huc_lt := p_div2_lt hu0.1
        have hwb := hwblk_eq u (p_lt_2nc_8mv hu0.1 hnc_le); simp only [huw, ite_false] at hwb
        refine ⟨hu0.1, by rw [hsz_eq _ huc_lt]; exact hu0.2.1, ?_, fun hbin => ?_⟩
        · by_cases hsame : u / 2 = w.toNat / 2
          · rw [hsame, hcid_l0, hcid_l1]; exact Or.inl (hother_of_pair hl hu_old huw hsame)
          · rw [hlit_other_c _ huc_lt hsame 0 (Nat.lt_of_lt_of_le (by decide) hu0.2.1),
              hlit_other_c _ huc_lt hsame 1 (Nat.lt_of_lt_of_le (by decide) hu0.2.1)]
            exact hu0.2.2.1
        · rw [hmv', hmv_eq, hwb] at hbin; have hb0 := hu0.2.2.2 (by rw [hmv_eq]; exact hbin)
          have hne_c : u / 2 ≠ w.toNat / 2 := fun hsame => by
            have h1 := hb0.1; rw [hsame, hsz_dk] at h1
            exact Nat.ne_of_gt (Nat.lt_of_le_of_lt hri_ge hri_lt) h1
          rw [hmv', hmv_eq, hwb, hsz_eq _ huc_lt,
            hlit_other_c _ huc_lt hne_c 0 (Nat.lt_of_lt_of_le (by decide) hu0.2.1),
            hlit_other_c _ huc_lt hne_c 1 (Nat.lt_of_lt_of_le (by decide) hu0.2.1)]
          simpa only [hmv_eq] using hb0
    · rw [hnv'] at hl1 hl2
      have hloc_w : ∀ {li}, li < 2 * (scra[fkhNv]?.getD 0#32).toNat →
          w.toNat ∈ chains2[li]?.getD [] → li = repl.toNat := fun {li} hli hw_in =>
        Classical.byContradiction fun heq =>
          dk6_chains_disjoint_at (hch2_len.symm ▸ hli) (hch2_len.symm ▸ hrepl_lt)
            heq hnd2 hw_in (by rw [hch2_repl]; simp)
      by_cases hw1_eq : w1 = w.toNat
      · subst hw1_eq; rw [hcid_l0, hcid_l1]
        exact Or.inr ⟨hloc_w hl1 hw1,
          hother_of_pair hl2 (hmem2_old hl2 hw2 hne.symm) hne.symm hdiv.symm⟩
      · by_cases hw2_eq : w2 = w.toNat
        · subst hw2_eq; rw [hdiv, hcid_l0, hcid_l1]
          exact Or.inl ⟨hother_of_pair hl1 (hmem2_old hl1 hw1 hw1_eq) hw1_eq hdiv, hloc_w hl2 hw2⟩
        · have hw1_old := hmem2_old hl1 hw1 hw1_eq; have hw2_old := hmem2_old hl2 hw2 hw2_eq
          have hne_c := p_div2_ne_three hne hw1_eq hw2_eq hdiv
          have hw1_info := hsem.w_ok.2.2.2.1 l1 hl1 w1 hw1_old; have hwc_lt := p_div2_lt hw1_info.1
          rw [hlit_other_c _ hwc_lt hne_c 0 (Nat.lt_of_lt_of_le (by decide) hw1_info.2.1),
            hlit_other_c _ hwc_lt hne_c 1 (Nat.lt_of_lt_of_le (by decide) hw1_info.2.1)]
          exact hsem.w_ok.2.2.2.2 l1 hl1 l2 hl2 w1 hw1_old w2 hw2_old hne hdiv
  refine ⟨⟨chains2, pre, suf',
    ⟨hcp.buf, hcp.cl, hcp.units, ⟨chains2, hw_ok'⟩, hcp.trail, hcp.flags⟩,
    dk6_origPres_trans hsem.orig hcp.orig,
    by rw [hpr_lo _ (p_reg_lt_base 9 2 11 (Nat.lt_of_lt_of_le hflit (p_mul2_le hnv_le)) rfl)]
       exact hsem.flit_false,
    hw_ok', hch2_flit, hsem.prev_ok, dk6_wchain_congr (fun u hu => ?_) (hnxt ▸ hrest)⟩⟩
  have hu_mem : u ∈ chains[flit.toNat]?.getD [] := by rw [hsem.split, hsuf]; simp [hu]
  have hu8 := p_lt_2nc_8mv (hsem.w_ok.2.2.2.1 flit.toNat hflit u hu_mem).1 hnc_le
  have huw : u ≠ w.toNat := fun heq =>
    (List.nodup_cons.mp (List.nodup_append.mp hflit_nd).2.1).1 (heq ▸ hu)
  have hut : ¬ (tr.toNat < 8 * mv.toNat ∧ u = tr.toNat) :=
    fun ⟨hlt, heq⟩ => htr_not_flit hlt u hu_mem heq
  have hup : ¬ (prev.toNat < 2 * nc0.toNat ∧ u = prev.toNat) := fun ⟨hplt, heq⟩ =>
    (List.nodup_append.mp hflit_nd).2.2 prev.toNat (hprev_in_flit hplt) u
      (List.mem_cons_of_mem _ hu) heq.symm
  have h1 := hwnext_eq u hu8; dsimp only [tr] at hut
  simp only [huw, hut, hup, ite_false] at h1; exact h1

/-! ## 5. Callee Call Wrappers (`add_ticks` & `assign`) -/

public theorem fidProp_call_add_ticks {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {scr0 scra : List (BitVec 32)}
    {mv rv : BitVec 32} {delta : BitVec 64} {ma : Mem 64}
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" (defKittenAddTicksSpecWith Fr))
    (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv)
    (hFr : Fr hp h scr0.length R) (hmin : fidK6MinLen ≤ scr0.length)
    (hma : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) ma)
    (hk : FidPropKeep scr0 mv.toNat scra)
    (hcont : ∀ (tk' : BitVec 32) (mb : Mem 64),
      FidPropKeep scr0 mv.toNat (scra.set fkhTicks tk') →
      (scra.set fkhTicks tk')[4196]? = scra[4196]? →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf (scra.set fkhTicks tk') ⋆ R) mb →
      Q (rv, ()) mb) :
    wp Γ Q X
      (Expr.call (as := [i64, i64]) (bs := []) "kissat_def_kitten_add_ticks"
        (Arg.var hp, Arg.var delta, PUnit.unit) fun _ =>
        Expr.ret (Arg.var rv, ())) ma := by
  refine wp_call_of_spec _ _ (hTicks (hp, delta, ()) ma _ X
    ⟨h, scra, R, by rw [hk.len]; exact hmin, by rw [hk.len]; exact hFr, hma, fun tk' mb hmb =>
      head_wp_ret rfl (hcont tk' mb (fidPropKeep_set_noncl hmv_eq hk (Or.inr (Or.inl rfl)))
        (List.getElem?_set_ne (by unfold fkhTicks; decide)) hmb)⟩)

public theorem fidProp_call_assign {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost} {scr0 scra : List (BitVec 32)}
    {mv lit rsn_cid : BitVec 32} {ma : Mem 64} {J : Cont []}
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr))
    (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv)
    (hFr : Fr hp h scr0.length R)
    (hma : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) ma)
    (hk : FidPropKeep scr0 mv.toNat scra)
    (hcont : ∀ (scrb : List (BitVec 32)) (mb : Mem 64),
      FidPropKeep scr0 mv.toNat scrb →
      DefK6AssignFrame scra scrb →
      (DefK6AssignPre scra lit rsn_cid →
        DefK6Inv scrb ∧
        ∀ l < 2 * (scra[fkhNv]?.getD 0#32).toNat,
          scra[4224 + 9 * mv.toNat + l]?.getD 0#32 ≠ 0#32 →
          scrb[4224 + 9 * mv.toNat + l]? = scra[4224 + 9 * mv.toNat + l]?) →
      scrb[4196]? = scra[4196]? →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb →
      wp Γ Q X (Expr.jump J ()) mb) :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_assign"
        (Arg.var hp, Arg.var lit, Arg.var rsn_cid, PUnit.unit) fun _ =>
        Expr.jump J ()) ma := by
  have hmva := fidPropKeep_mv hmv_eq hk
  exact wp_call_of_spec _ _ (hAssign (hp, lit, rsn_cid, ()) ma _ X
    ⟨h, scra, R, hk.buf, by rw [hk.len]; exact hFr, hma, fun scrb mb hbufb hfr hsem hmb =>
      hcont scrb mb (fidPropKeep_of_assign hmv_eq hk hbufb hfr) hfr
        (by simpa only [hmva] using hsem) (hfr.2.1 4196 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)) hmb⟩)

/-! ## 6. Long-Clause Replacement Block (`D7d`: `fidPropReplExpr` & `fidProp_repl_wp`) -/

public noncomputable abbrev fidPropReplMoveExpr (pScr : BitVec 64)
    (mv mv4 nc flit cid prev next wsteps' other off ri repl : BitVec 32)
    (ticks1 props' : BitVec 64)
    (J_loop : Cont [i64, i64, i32, i32, i32]) : Expr Val Cont [i32] :=
  let o_whead : BitVec 32 := 4224 + 11 * mv
  let o_wnext : BitVec 32 := 4224 + 13 * mv
  let o_wblk : BitVec 32 := 4224 + 21 * mv
  let o_wtail : BitVec 32 := 4224 + 45 * mv
  let o_arena : BitVec 32 := 4224 + 47 * mv
  scrOffPtr pScr (Arg.var o_arena) (Arg.var off) fun p =>
  Expr.store (Arg.var (t := i32) other) (Arg.var p.fst)
    (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                 args := (Arg.var o_arena, Arg.var off, ()) } fun p0 =>
     scrOffPtr pScr (Arg.var p0.fst) (Arg.imm 1) fun p =>
     Expr.store (Arg.var (t := i32) repl) (Arg.var p.fst)
       (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var o_arena, Arg.var off, ()) } fun p0 =>
        scrOffPtr pScr (Arg.var p0.fst) (Arg.var ri) fun p =>
        Expr.store (Arg.var (t := i32) flit) (Arg.var p.fst)
          (Expr.group (sig := [[]]) (fun _ =>
             Blocks.cons (fun _ =>
               Expr.group (sig := [[]]) (fun _ =>
                 Blocks.cons (fun _ =>
                   scrOffPtr pScr (Arg.var o_wblk) (Arg.var cid) fun p =>
                   Expr.store (Arg.var (t := i32) other) (Arg.var p.fst)
                     (scrOffPtr pScr (Arg.var o_wnext) (Arg.var cid) fun p =>
                      Expr.store (t := i32) (Arg.imm 4294967295) (Arg.var p.fst)
                        (scrOffPtr pScr (Arg.var o_wtail) (Arg.var repl) fun p =>
                         Expr.load i32 (Arg.var p.fst) fun ld_19 =>
                         Expr.group (sig := [[]]) (fun _ =>
                           Blocks.cons (fun _ =>
                             scrOffPtr pScr (Arg.var o_wtail) (Arg.var repl) fun p =>
                             Expr.store (Arg.var (t := i32) cid) (Arg.var p.fst)
                               (Expr.jump J_loop (Arg.var ticks1, Arg.var props',
                                 Arg.var prev, Arg.var next, Arg.var wsteps', ())))
                             Blocks.nil) fun Js =>
                         Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                                     args := (Arg.var mv4, Arg.imm 1, ()) } fun p =>
                         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32
                                       Ty.bool (by decide),
                                     args := (Arg.var ld_19, Arg.var p.fst, ()) } fun p =>
                         Expr.jnz (Arg.var p.fst)
                           (scrOffPtr pScr (Arg.var o_whead) (Arg.var repl) fun p =>
                            Expr.store (Arg.var (t := i32) cid) (Arg.var p.fst)
                              (Expr.jump Js.fst ()))
                           (scrOffPtr pScr (Arg.var o_wnext) (Arg.var ld_19) fun p =>
                            Expr.store (Arg.var (t := i32) cid) (Arg.var p.fst)
                              (Expr.jump Js.fst ()))))) Blocks.nil) fun Js =>
               scrOffPtr pScr (Arg.var o_wtail) (Arg.var flit) fun p =>
               Expr.load i32 (Arg.var p.fst) fun ld_19 =>
               Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool
                             (by decide),
                           args := (Arg.var ld_19, Arg.var cid, ()) } fun p =>
               Expr.jnz (Arg.var p.fst)
                 (scrOffPtr pScr (Arg.var o_wtail) (Arg.var flit) fun p =>
                  Expr.group (sig := [[i32]]) (fun _ =>
                    Blocks.cons (fun p_124 =>
                      Expr.store (Arg.var (t := i32) p_124.fst) (Arg.var p.fst)
                        (Expr.jump Js.fst ())) Blocks.nil) fun Js =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                              args := (Arg.var nc, Arg.imm 1, ()) } fun p =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool
                                (by decide),
                              args := (Arg.var prev, Arg.var p.fst, ()) } fun p =>
                  Expr.jnz (Arg.var p.fst)
                    (Expr.jump Js.fst (Arg.imm 4294967295, ()))
                    (Expr.jump Js.fst (Arg.var prev, ())))
                 (Expr.jump Js.fst ())) Blocks.nil) fun Js =>
             Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                         args := (Arg.var nc, Arg.imm 1, ()) } fun p =>
             Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool
                           (by decide),
                         args := (Arg.var prev, Arg.var p.fst, ()) } fun p =>
             Expr.jnz (Arg.var p.fst)
               (scrOffPtr pScr (Arg.var o_whead) (Arg.var flit) fun p =>
                Expr.store (Arg.var (t := i32) next) (Arg.var p.fst) (Expr.jump Js.fst ()))
               (scrOffPtr pScr (Arg.var o_wnext) (Arg.var prev) fun p =>
                Expr.store (Arg.var (t := i32) next) (Arg.var p.fst) (Expr.jump Js.fst ())))))

@[expose] public noncomputable def fidPropReplExpr (pScr hp : BitVec 64)
    (mv mv4 nv nc flit cid prev next wsteps' other off sz c_id : BitVec 32)
    (ticks1 props' : BitVec 64)
    (J_loop : Cont [i64, i64, i32, i32, i32]) : Expr Val Cont [i32] :=
  let o_vals : BitVec 32 := 4224 + 9 * mv
  let o_wblk : BitVec 32 := 4224 + 21 * mv
  let o_arena : BitVec 32 := 4224 + 47 * mv
  Expr.group (sig := [[i32, i32, i32]]) (fun _ =>
    Blocks.cons (fun p_122 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                  args := (Arg.var p_122.snd.fst, Arg.imm 4294967295, ()) } fun p_123 =>
      Expr.jnz (Arg.var p_123.fst)
        (fidPropReplMoveExpr pScr mv mv4 nc flit cid prev next wsteps' other off
          p_122.snd.fst p_122.snd.snd.fst ticks1 props' J_loop)
        (scrOffPtr pScr (Arg.var o_wblk) (Arg.var cid) fun p_127 =>
         Expr.store (Arg.var (t := i32) other) (Arg.var p_127.fst)
           (scrOffPtr pScr (Arg.var o_vals) (Arg.var other) fun p_131 =>
            Expr.load i32 (Arg.var p_131.fst) fun ld =>
            Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                        args := (Arg.var ld, Arg.imm 2, ()) } fun p_132 =>
            Expr.jnz (Arg.var p_132.fst)
              (Expr.let_ { sig := [i32], code := OpCode.sext 32 64,
                           args := (Arg.imm 4, ()) } fun p_133 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.lshr i64,
                           args := (Arg.var props', Arg.var p_133.fst, ()) } fun p_134 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var ticks1, Arg.var p_134.fst, ()) } fun p_135 =>
               Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var p_135.fst, Arg.imm 1, ()) } fun p_136 =>
               Expr.call (as := [i64, i64]) (bs := []) "kissat_def_kitten_add_ticks"
                 (Arg.var hp, Arg.var p_136.fst, PUnit.unit) fun _ =>
                 Expr.ret (Arg.var c_id, ()))
              (Expr.group (sig := [[]]) (fun _ =>
                 Blocks.cons (fun _ =>
                   Expr.jump J_loop (Arg.var ticks1, Arg.var props',
                     Arg.var cid, Arg.var next, Arg.var wsteps', ())) Blocks.nil) fun Js =>
               Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool
                             (by decide),
                           args := (Arg.var ld, Arg.imm 0, ()) } fun p_133 =>
               Expr.jnz (Arg.var p_133.fst)
                 (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_assign"
                    (Arg.var hp, Arg.var other, Arg.var c_id, PUnit.unit) fun _ =>
                    Expr.jump Js.fst ())
                 (Expr.jump Js.fst ()))))) Blocks.nil) fun Js =>
  Expr.group (sig := [[i32]]) (fun Js_3 =>
    Blocks.cons (fun p =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                  args := (Arg.var p.fst, Arg.var sz, ()) } fun p_122 =>
      Expr.jnz (Arg.var p_122.fst)
        (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                     args := (Arg.var o_arena, Arg.var off, ()) } fun p_123 =>
         scrOffPtr pScr (Arg.var p_123.fst) (Arg.var p.fst) fun p_127 =>
         Expr.load i32 (Arg.var p_127.fst) fun ld_19 =>
         Expr.group (sig := [[]]) (fun _ =>
           Blocks.cons (fun _ =>
             Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                         args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
             Expr.jump Js_3.fst (Arg.var p.fst, ())) Blocks.nil) fun Js_4 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                     args := (Arg.var nv, Arg.imm 1, ()) } fun p_128 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                     args := (Arg.var ld_19, Arg.var p_128.fst, ()) } fun p_129 =>
         Expr.jnz (Arg.var p_129.fst)
           (scrOffPtr pScr (Arg.var o_vals) (Arg.var ld_19) fun p_133 =>
            Expr.load i32 (Arg.var p_133.fst) fun ld =>
            Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                        args := (Arg.var ld, Arg.imm 2, ()) } fun p_134 =>
            Expr.jnz (Arg.var p_134.fst)
              (Expr.jump Js.fst (Arg.var p.fst, Arg.var p.fst, Arg.var ld_19, ()))
              (Expr.jump Js_4.fst ()))
           (Expr.jump Js_4.fst ()))
        (Expr.jump Js.fst (Arg.var p.fst, Arg.imm 4294967295, Arg.imm 0, ()))) Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 2, ())

private def ReplPres (scra scr : List (BitVec 32)) (mv off ri : Nat) : Prop :=
  ∀ idx < scra.length,
    (idx < 4224 + 11 * mv ∨ (4224 + 29 * mv ≤ idx ∧ idx < 4224 + 45 * mv) ∨
      (4224 + 47 * mv ≤ idx ∧ idx ≠ 4224 + 47 * mv + off ∧
        idx ≠ 4224 + 47 * mv + off + 1 ∧ idx ≠ 4224 + 47 * mv + off + ri)) →
    scr[idx]? = scra[idx]?
private theorem replPres_set_mid {scra scr : List (BitVec 32)} {mv off ri j : Nat} {v : BitVec 32}
    (hp : ReplPres scra scr mv off ri) (hlo : 4224 + 11 * mv ≤ j) (hhi : j < 4224 + 29 * mv) :
    ReplPres scra (scr.set j v) mv off ri := fun idx hi hor => by
  have hne : j ≠ idx := by
    rcases hor with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 hlo)
    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hhi h1)
    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hhi
        (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right mv (by decide)) 4224) h1))
  rw [List.getElem?_set_ne hne]; exact hp idx hi hor
private theorem replPres_set_wt {scra scr : List (BitVec 32)} {mv off ri j : Nat} {v : BitVec 32}
    (hp : ReplPres scra scr mv off ri) (hlo : 4224 + 45 * mv ≤ j) (hhi : j < 4224 + 47 * mv) :
    ReplPres scra (scr.set j v) mv off ri := fun idx hi hor => by
  have hne : j ≠ idx := by
    rcases hor with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h1
        (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right mv (by decide)) 4224) hlo))
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h2 hlo)
    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hhi h1)
  rw [List.getElem?_set_ne hne]; exact hp idx hi hor
private theorem p_ne_ar_of_lt47 {j mv x : Nat} (h : j < 4224 + 47 * mv) : j ≠ 4224 + 47 * mv + x :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
private theorem p_ne_ar2_of_lt47 {j mv x y : Nat} (h : j < 4224 + 47 * mv) :
    j ≠ 4224 + 47 * mv + x + y :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

private def ReplArr3 (scra scr : List (BitVec 32)) (mv off ri : Nat)
    (other repl flit : BitVec 32) : Prop :=
  ReplPres scra scr mv off ri ∧
  scr[4224 + 47 * mv + off]?.getD 0#32 = other ∧
  scr[4224 + 47 * mv + off + 1]?.getD 0#32 = repl ∧
  scr[4224 + 47 * mv + off + ri]?.getD 0#32 = flit
private theorem replArr3_set_mid {scra scr : List (BitVec 32)} {mv off ri j : Nat}
    {other repl flit v : BitVec 32} (h : ReplArr3 scra scr mv off ri other repl flit)
    (hlo : 4224 + 11 * mv ≤ j) (hhi : j < 4224 + 29 * mv) :
    ReplArr3 scra (scr.set j v) mv off ri other repl flit :=
  have h47 : j < 4224 + 47 * mv := Nat.lt_of_lt_of_le hhi
    (Nat.add_le_add_left (Nat.mul_le_mul_right mv (by decide : 29 ≤ 47)) 4224)
  ⟨replPres_set_mid h.1 hlo hhi,
   by rw [List.getElem?_set_ne (p_ne_ar_of_lt47 h47)]; exact h.2.1,
   by rw [List.getElem?_set_ne (p_ne_ar2_of_lt47 h47)]; exact h.2.2.1,
   by rw [List.getElem?_set_ne (p_ne_ar2_of_lt47 h47)]; exact h.2.2.2⟩
private theorem replArr3_set_wt {scra scr : List (BitVec 32)} {mv off ri j : Nat}
    {other repl flit v : BitVec 32} (h : ReplArr3 scra scr mv off ri other repl flit)
    (hlo : 4224 + 45 * mv ≤ j) (hhi : j < 4224 + 47 * mv) :
    ReplArr3 scra (scr.set j v) mv off ri other repl flit :=
  ⟨replPres_set_wt h.1 hlo hhi,
   by rw [List.getElem?_set_ne (p_ne_ar_of_lt47 hhi)]; exact h.2.1,
   by rw [List.getElem?_set_ne (p_ne_ar2_of_lt47 hhi)]; exact h.2.2.1,
   by rw [List.getElem?_set_ne (p_ne_ar2_of_lt47 hhi)]; exact h.2.2.2⟩
private def ReplW2 (scra scr : List (BitVec 32)) (mv nv nc flit cid prev next : BitVec 32) : Prop :=
  (∀ l < 2 * nv.toNat,
    if l = flit.toNat ∧ 2 * nc.toNat ≤ prev.toNat then
      scr[4224 + 11 * mv.toNat + l]?.getD 0xFFFFFFFF#32 = next
    else scr[4224 + 11 * mv.toNat + l]? = scra[4224 + 11 * mv.toNat + l]?) ∧
  (∀ l < 2 * nv.toNat,
    if l = flit.toNat ∧ scra[4224 + 45 * mv.toNat + flit.toNat]?.getD 0#32 = cid then
      scr[4224 + 45 * mv.toNat + l]?.getD 0xFFFFFFFF#32 =
        (if 2 * nc.toNat ≤ prev.toNat then 0xFFFFFFFF#32 else prev)
    else scr[4224 + 45 * mv.toNat + l]? = scra[4224 + 45 * mv.toNat + l]?) ∧
  (∀ u < 8 * mv.toNat,
    if prev.toNat < 2 * nc.toNat ∧ u = prev.toNat then
      scr[4224 + 13 * mv.toNat + u]?.getD 0xFFFFFFFF#32 = next
    else scr[4224 + 13 * mv.toNat + u]? = scra[4224 + 13 * mv.toNat + u]?) ∧
  (∀ u < 8 * mv.toNat, scr[4224 + 21 * mv.toNat + u]? = scra[4224 + 21 * mv.toNat + u]?)

private theorem fidProp_repl_move_wp (Γ : Env) (h : FullHdr) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [i32]) (X : XPost) (scr0 scra : List (BitVec 32))
    (mv mv4 nv nc acap flit cid prev next wsteps' other off sz ri repl : BitVec 32)
    (ticks1 props' : BitVec 64) (J_loop : Cont [i64, i64, i32, i32, i32]) (ma : Mem 64)
    (hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv) (hnv_eq : scr0[fkhNv]?.getD 0#32 = nv)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192) (hnv_le : nv.toNat ≤ mv.toNat)
    (hnc_le : nc.toNat ≤ 4 * mv.toNat) (hlen_scr : 4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length)
    (hbge : 4224 + 47 * mv.toNat ≤ scr0.length) (hcap_lt : scr0.length < 2 ^ 30)
    (hmv4 : mv4.toNat = 4 * mv.toNat)
    (hflit : flit.toNat < 2 * nv.toNat) (hcid : cid.toNat < 2 * nc.toNat)
    (hnext : next = scra[4224 + 13 * mv.toNat + cid.toNat]?.getD 0#32)
    (hoff : off = scra[4224 + 29 * mv.toNat + cid.toNat / 2]?.getD 0#32)
    (hsz : sz = scra[4224 + 33 * mv.toNat + cid.toNat / 2]?.getD 0#32 &&& 0xFFFF#32)
    (hoth_eq : other = BitVec.ofNat 32 (dk6Lit scra (cid.toNat / 2) 0) ^^^
      BitVec.ofNat 32 (dk6Lit scra (cid.toNat / 2) 1) ^^^ flit)
    (hother : other.toNat < 2 * nv.toNat)
    (hsz_ge : 2 ≤ sz.toNat) (hsz_le : sz.toNat ≤ 65535) (hos_le : off.toNat + sz.toNat ≤ acap.toNat)
    (hri_ge : 2 ≤ ri.toNat) (hri_lt : ri.toNat < sz.toNat) (hrepl_lt : repl.toNat < 2 * nv.toNat)
    (hrepl_eq : repl = scra[4224 + 47 * mv.toNat + off.toNat + ri.toNat]?.getD 0#32)
    (hrepl_nf : scra[4224 + 9 * mv.toNat + repl.toNat]?.getD 0#32 ≠ 2#32)
    (hka : FidPropKeep scr0 mv.toNat scra)
    (hsema : DefK6Inv scr0 → PropWatchSem scr0 scra mv nc flit prev cid)
    (hma : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) ma)
    (hJloop : ∀ (scrb : List (BitVec 32)) (prev' : BitVec 32) (mb : Mem 64),
      FidPropKeep scr0 mv.toNat scrb →
      (DefK6Inv scr0 → PropWatchSem scr0 scrb mv nc flit prev' next) → scrb[4196]? = scra[4196]? →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb →
      wp Γ Q X (Expr.jump J_loop (Arg.var ticks1, Arg.var props', Arg.var prev',
        Arg.var next, Arg.var wsteps', ())) mb) :
    wp Γ Q X (fidPropReplMoveExpr h.scratch_buf mv mv4 nc flit cid prev next wsteps' other off
      ri repl ticks1 props' J_loop) ma := by
  have _ := hmv_lo; have _ := hsz_le
  have hmva := fidPropKeep_mv hmv_eq hka
  have hnva : scra[fkhNv]?.getD 0#32 = nv := by rw [hka.lo fkhNv (by decide), hnv_eq]
  have hla : scra.length = scr0.length := hka.len
  have h2nc_le8 : 2 * nc.toNat ≤ 8 * mv.toNat := Nat.mul_assoc 2 4 mv.toNat ▸ p_mul2_le hnc_le
  have h8mv_lt32 : 8 * mv.toNat < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hmv_hi) (by decide)
  have hnc2 : (nc <<< (1 : Nat)).toNat = 2 * nc.toNat :=
    scr_bv32_shl1_nat (Nat.lt_of_le_of_lt h2nc_le8 h8mv_lt32)
  have hmc2 : (mv4 <<< (1 : Nat)).toNat = 8 * mv.toNat := by
    have h2 : 2 * mv4.toNat = 8 * mv.toNat := by rw [hmv4, ← Nat.mul_assoc]
    rw [scr_bv32_shl1_nat (h2.symm ▸ h8mv_lt32), h2]
  have hflit_2mv := Nat.lt_of_lt_of_le hflit (p_mul2_le hnv_le)
  have hrepl_2mv := Nat.lt_of_lt_of_le hrepl_lt (p_mul2_le hnv_le)
  have hcid8 := p_lt_2nc_8mv hcid hnc_le
  have har0_lt0 : 4224 + 47 * mv.toNat + off.toNat < scr0.length :=
    p_ar_lt_len (Nat.lt_of_lt_of_le
      (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide) hsz_ge)) hos_le) hlen_scr
  have har0_lt : 4224 + 47 * mv.toNat + off.toNat < scra.length := hla.symm ▸ har0_lt0
  refine scr_off_store_wp (scr_off_k_add_lt 47 har0_lt (hla ▸ hcap_lt)) har0_lt hma fun m1 hm1 => ?_
  have har1_lt0 : 4224 + 47 * mv.toNat + off.toNat + 1 < scr0.length :=
    Nat.add_assoc _ _ _ ▸ p_ar_lt_len
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide) hsz_ge) _) hos_le)
      hlen_scr
  have har1_lt : 4224 + 47 * mv.toNat + off.toNat + 1 <
      (scra.set (4224 + 47 * mv.toNat + off.toNat) other).length := by
    rw [List.length_set, hla]; exact har1_lt0
  refine head_wp_add rfl rfl <| head_wp_add rfl rfl <|
    scr_ptr_wp (scr_off_k_add2 (mv := mv) (a := off) (b := 1#32) 47
      (Nat.lt_trans har1_lt0 (Nat.lt_trans hcap_lt (by decide)))) <|
    scr_store_at_wp har1_lt hm1 fun m2 hm2 => ?_
  have harri_lt0 : 4224 + 47 * mv.toNat + off.toNat + ri.toNat < scr0.length :=
    Nat.add_assoc _ _ _ ▸ p_ar_lt_len
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hri_lt _) hos_le) hlen_scr
  have harri_lt : 4224 + 47 * mv.toNat + off.toNat + ri.toNat <
      ((scra.set (4224 + 47 * mv.toNat + off.toNat) other).set
        (4224 + 47 * mv.toNat + off.toNat + 1) repl).length := by
    rw [List.length_set, List.length_set, hla]; exact harri_lt0
  refine scr_add2_store_wp (scr_off_k_add2 (mv := mv) (a := off) (b := ri) 47
      (Nat.lt_trans harri_lt0 (Nat.lt_trans hcap_lt (by decide)))) harri_lt hm2 fun m3 hm3 => ?_
  let scr3 := ((scra.set (4224 + 47 * mv.toNat + off.toNat) other).set
    (4224 + 47 * mv.toNat + off.toNat + 1) repl).set
    (4224 + 47 * mv.toNat + off.toNat + ri.toNat) flit
  have hl3 : scr3.length = scr0.length := by simp [scr3, hla]
  have hk3 : FidPropKeep scr0 mv.toNat scr3 :=
    fidPropKeep_set_noncl hmv_eq (fidPropKeep_set_noncl hmv_eq (keep_set_hi 47 hmv_eq hka rfl)
      (Or.inr (Or.inr (Or.inr (Nat.le_trans (p_reg_ge_base 45 47 rfl) (Nat.le_add_right _ _))))))
      (Or.inr (Or.inr (Or.inr (Nat.le_trans (p_reg_ge_base 45 47 rfl) (Nat.le_add_right _ _)))))
  have hscr3_ne : ∀ idx, idx ≠ 4224 + 47 * mv.toNat + off.toNat →
      idx ≠ 4224 + 47 * mv.toNat + off.toNat + 1 →
      idx ≠ 4224 + 47 * mv.toNat + off.toNat + ri.toNat → scr3[idx]? = scra[idx]? :=
    fun _ h1 h2 h3 => by
      dsimp only [scr3]
      rw [List.getElem?_set_ne h3.symm, List.getElem?_set_ne h2.symm, List.getElem?_set_ne h1.symm]
  have hscr3_lt47 : ∀ idx, idx < 4224 + 47 * mv.toNat → scr3[idx]? = scra[idx]? := fun idx h =>
    hscr3_ne idx (p_ne_ar_of_lt47 h) (p_ne_ar2_of_lt47 h) (p_ne_ar2_of_lt47 h)
  have ha33 : ReplArr3 scra scr3 mv.toNat off.toNat ri.toNat other repl flit :=
    ⟨fun idx _ hor => by
      rcases hor with h1 | ⟨_, h2⟩ | ⟨_, h1, h2, h3⟩
      · exact hscr3_lt47 idx
          (Nat.lt_of_lt_of_le h1 (Nat.add_zero _ ▸ p_reg_ge_base 11 47 (x := 0) rfl))
      · exact hscr3_lt47 idx
          (Nat.lt_of_lt_of_le h2 (Nat.add_zero _ ▸ p_reg_ge_base 45 47 (x := 0) rfl))
      · exact hscr3_ne idx h1 h2 h3,
     by dsimp only [scr3]
        rw [List.getElem?_set_ne (Nat.ne_of_gt
          (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (by decide) hri_ge))),
          List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self _)),
          List.getElem?_set_self har0_lt, Option.getD_some],
     by dsimp only [scr3]
        rw [List.getElem?_set_ne (Nat.ne_of_gt
          (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide) hri_ge) _)),
          List.getElem?_set_self har1_lt, Option.getD_some],
     by dsimp only [scr3]; rw [List.getElem?_set_self harri_lt, Option.getD_some]⟩
  refine wp_join0 (fun mj1 => ∃ scrj1, FidPropKeep scr0 mv.toNat scrj1 ∧
      ReplArr3 scra scrj1 mv.toNat off.toNat ri.toNat other repl flit ∧
      (∀ l < 2 * nv.toNat,
        if l = flit.toNat ∧ 2 * nc.toNat ≤ prev.toNat then
          scrj1[4224 + 11 * mv.toNat + l]?.getD 0xFFFFFFFF#32 = next
        else scrj1[4224 + 11 * mv.toNat + l]? = scra[4224 + 11 * mv.toNat + l]?) ∧
      (∀ l < 2 * nv.toNat, scrj1[4224 + 45 * mv.toNat + l]? = scra[4224 + 45 * mv.toNat + l]?) ∧
      (∀ u < 8 * mv.toNat,
        if prev.toNat < 2 * nc.toNat ∧ u = prev.toNat then
          scrj1[4224 + 13 * mv.toNat + u]?.getD 0xFFFFFFFF#32 = next
        else scrj1[4224 + 13 * mv.toNat + u]? = scra[4224 + 13 * mv.toNat + u]?) ∧
      (∀ u < 8 * mv.toNat, scrj1[4224 + 21 * mv.toNat + u]? = scra[4224 + 21 * mv.toNat + u]?) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrj1 ⋆ R) mj1)
    (fun _ mj1 hj1 => by
      rcases hj1 with ⟨scrj1, hkj1, ha3j1, hwhj1, hwtj1, hwnj1, hwbj1, hmj1⟩; rw [Blocks.get_here]
      refine wp_join0 (fun mj2 => ∃ scrj2, FidPropKeep scr0 mv.toNat scrj2 ∧
          ReplArr3 scra scrj2 mv.toNat off.toNat ri.toNat other repl flit ∧
          ReplW2 scra scrj2 mv nv nc flit cid prev next ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrj2 ⋆ R) mj2)
        (fun _ mj2 hj2 => by
          rcases hj2 with ⟨scrj2, hkj2, ha3j2, hw2, hmj2⟩; rw [Blocks.get_here]
          have hl2 := hkj2.len; have hi21 := scr_reg_lt 21 8 hcid8 (hl2 ▸ hbge)
          refine scr_off_store_wp (scr_off_k_add_lt 21 hi21 (hl2 ▸ hcap_lt)) hi21 hmj2
            fun m4 hm4 => ?_
          have hi13 := scr_reg_lt 13 8 (mv := mv.toNat) (x := cid.toNat)
            (len := (scrj2.set (4224 + 21 * mv.toNat + cid.toNat) other).length)
            hcid8 (by rw [List.length_set, hl2]; exact hbge)
          refine head_wp_add rfl rfl <|
            scr_ptr_wp (scr_off_k_add_lt 13 hi13 (by rw [List.length_set, hl2]; exact hcap_lt)) <|
            wp_store_array (t := i32) (by decide) rfl hi13 (by framecalc) fun m5 hm5_raw => ?_
          dsimp only [Arg.val] at hm5_raw
          have hm5 : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf
              ((scrj2.set (4224 + 21 * mv.toNat + cid.toNat) other).set
                (4224 + 13 * mv.toNat + cid.toNat) 0xFFFFFFFF#32) ⋆ R) m5 := by framecalc
          let scr5 := (scrj2.set (4224 + 21 * mv.toNat + cid.toNat) other).set
            (4224 + 13 * mv.toNat + cid.toNat) 0xFFFFFFFF#32
          have hl5 : scr5.length = scr0.length := by simp [scr5, hl2]
          have hk5 : FidPropKeep scr0 mv.toNat scr5 :=
            keep_set_mid 13 8 hmv_eq (keep_set_mid 21 8 hmv_eq hkj2 hcid8 rfl rfl) hcid8 rfl rfl
          have ha35 : ReplArr3 scra scr5 mv.toNat off.toNat ri.toNat other repl flit :=
            replArr3_set_mid (replArr3_set_mid ha3j2 (p_reg_ge_base 11 21 rfl)
              (p_reg_lt_base 21 8 29 hcid8 rfl)) (p_reg_ge_base 11 13 rfl)
              (p_reg_lt_base 13 8 29 hcid8 rfl)
          have hi45_r := scr_reg_lt 45 2 hrepl_2mv (hl5 ▸ hbge)
          refine scr_off_load_wp (scr_off_k_add_lt 45 hi45_r (hl5 ▸ hcap_lt)) hi45_r hm5 ?_
          let tr := scr5[4224 + 45 * mv.toNat + repl.toNat]'hi45_r
          have htr_eq : repl.toNat ≠ flit.toNat →
              tr = scra[4224 + 45 * mv.toNat + repl.toNat]?.getD 0#32 := fun hne_rf => by
            have h1 : scr5[4224 + 45 * mv.toNat + repl.toNat]? =
                scrj2[4224 + 45 * mv.toNat + repl.toNat]? := by
              dsimp only [scr5]; rw [List.getElem?_set_ne (p_reg_ne_lo 13 8 45 hcid8 rfl),
                List.getElem?_set_ne (p_reg_ne_lo 21 8 45 hcid8 rfl)]
            have h2 := hw2.2.1 repl.toNat hrepl_lt; simp only [hne_rf, false_and, ite_false] at h2
            rw [← Option.some_inj, ← List.getElem?_eq_getElem hi45_r, h1, h2,
              List.getElem?_eq_getElem (p_reg_lt_len 45 2 hrepl_2mv (hla.symm ▸ hlen_scr) rfl),
              Option.getD_some]
          refine wp_join0 (fun mj3 => ∃ scrj3, FidPropKeep scr0 mv.toNat scrj3 ∧
              ReplArr3 scra scrj3 mv.toNat off.toNat ri.toNat other repl flit ∧
              (repl.toNat ≠ flit.toNat →
                (∀ l < 2 * nv.toNat,
                  if l = repl.toNat then
                    if 8 * mv.toNat ≤ (scra[4224 + 45 * mv.toNat + repl.toNat]?.getD 0#32).toNat
                    then scrj3[4224 + 11 * mv.toNat + l]?.getD 0xFFFFFFFF#32 = cid
                    else scrj3[4224 + 11 * mv.toNat + l]? = scra[4224 + 11 * mv.toNat + l]?
                  else if l = flit.toNat ∧ 2 * nc.toNat ≤ prev.toNat then
                    scrj3[4224 + 11 * mv.toNat + l]?.getD 0xFFFFFFFF#32 = next
                  else scrj3[4224 + 11 * mv.toNat + l]? = scra[4224 + 11 * mv.toNat + l]?) ∧
                (∀ l < 2 * nv.toNat,
                  if l = flit.toNat ∧ scra[4224 + 45 * mv.toNat + flit.toNat]?.getD 0#32 = cid then
                    scrj3[4224 + 45 * mv.toNat + l]?.getD 0xFFFFFFFF#32 =
                      (if 2 * nc.toNat ≤ prev.toNat then 0xFFFFFFFF#32 else prev)
                  else scrj3[4224 + 45 * mv.toNat + l]? = scra[4224 + 45 * mv.toNat + l]?) ∧
                (∀ u < 8 * mv.toNat,
                  if (scra[4224 + 45 * mv.toNat + repl.toNat]?.getD 0#32).toNat < 8 * mv.toNat ∧
                      u = (scra[4224 + 45 * mv.toNat + repl.toNat]?.getD 0#32).toNat then
                    scrj3[4224 + 13 * mv.toNat + u]?.getD 0xFFFFFFFF#32 = cid
                  else if u = cid.toNat then
                    scrj3[4224 + 13 * mv.toNat + u]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
                  else if prev.toNat < 2 * nc.toNat ∧ u = prev.toNat then
                    scrj3[4224 + 13 * mv.toNat + u]?.getD 0xFFFFFFFF#32 = next
                  else scrj3[4224 + 13 * mv.toNat + u]? = scra[4224 + 13 * mv.toNat + u]?) ∧
                (∀ u < 8 * mv.toNat,
                  if u = cid.toNat then scrj3[4224 + 21 * mv.toNat + u]?.getD 0#32 = other
                  else scrj3[4224 + 21 * mv.toNat + u]? = scra[4224 + 21 * mv.toNat + u]?)) ∧
              (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrj3 ⋆ R) mj3)
            (fun _ mj3 hj3 => by
              rcases hj3 with ⟨scrj3, hkj3, ha3j3, hsemj3, hmj3⟩; rw [Blocks.get_here]
              have hl3' := hkj3.len; have hi45_r3 := scr_reg_lt 45 2 hrepl_2mv (hl3' ▸ hbge)
              refine scr_off_store_wp (scr_off_k_add_lt 45 hi45_r3 (hl3' ▸ hcap_lt))
                hi45_r3 hmj3 fun mf hmf => ?_
              have ha3f := replArr3_set_wt (v := cid) ha3j3 (p_reg_ge_base 45 45 rfl)
                (p_reg_lt_base 45 2 47 hrepl_2mv rfl)
              refine hJloop (scrj3.set (4224 + 45 * mv.toNat + repl.toNat) cid) prev mf
                (keep_set_hi 45 hmv_eq hkj3 rfl) (fun hinv0 => ?_)
                (ha3f.1 4196 (p_hdr_lt (hla.symm ▸ hlen_scr) rfl)
                  (Or.inl (p_hdr_lt_base 11 (by decide)))) hmf
              have hsem0 := hsema hinv0
              have ⟨hwh3, hwt3, hwn3, hwb3⟩ := hsemj3 fun heq =>
                hrepl_nf (heq ▸ propWatchSem_flit_false hsem0)
              refine propWatchSem_d7d_replace hmva hmv_hi hnc_le (hnva ▸ hflit) hcid hnext hoff hsz
                hoth_eq (hnva ▸ hother) hri_ge hri_lt hrepl_eq (hnva ▸ hrepl_lt) hrepl_nf hsem0
                (by rw [List.length_set, hl3', hla]) ha3f.1 ha3f.2.1 ha3f.2.2.1 ha3f.2.2.2
                (fun l hl => by rw [hnva] at hl; rw [List.getElem?_set_ne
                  (p_reg_ne_hi 11 2 45 (y := repl.toNat)
                    (Nat.lt_of_lt_of_le hl (p_mul2_le hnv_le)) rfl)]; exact hwh3 l hl)
                (fun l hl => by
                  rw [hnva] at hl
                  by_cases hlr : l = repl.toNat
                  · subst hlr
                    simp only [ite_true, List.getElem?_set_self hi45_r3, Option.getD_some]
                  · simp only [hlr, ite_false]
                    rw [List.getElem?_set_ne (p_same_ne (Ne.symm hlr))]; exact hwt3 l hl)
                (fun u hu => by rw [List.getElem?_set_ne
                  (p_reg_ne_hi 13 8 45 (y := repl.toNat) hu rfl)]; exact hwn3 u hu)
                (fun u hu => by rw [List.getElem?_set_ne
                  (p_reg_ne_hi 21 8 45 (y := repl.toNat) hu rfl)]; exact hwb3 u hu))
            (fun J3 hJ3 => ?_)
          refine head_wp_shl_imm rfl rfl <| scr_jnz_uge (fun htr_ge => ?_) (fun htr_lt => ?_)
          · change (mv4 <<< (1 : Nat)).toNat ≤ tr.toNat at htr_ge; rw [hmc2] at htr_ge
            have hi11_r := scr_reg_lt 11 2 hrepl_2mv (hl5 ▸ hbge)
            refine scr_off_store_wp (scr_off_k_add_lt 11 hi11_r (hl5 ▸ hcap_lt)) hi11_r hm5
              fun m6 hm6 => ?_
            have hne6 : ∀ idx, idx ≠ 4224 + 11 * mv.toNat + repl.toNat →
                idx ≠ 4224 + 13 * mv.toNat + cid.toNat → idx ≠ 4224 + 21 * mv.toNat + cid.toNat →
                (scr5.set (4224 + 11 * mv.toNat + repl.toNat) cid)[idx]? = scrj2[idx]? :=
              fun _ h1 h2 h3 => by rw [List.getElem?_set_ne h1.symm]; dsimp only [scr5]
                                   rw [List.getElem?_set_ne h2.symm, List.getElem?_set_ne h3.symm]
            refine head_wp_jump rfl rfl (hJ3 m6 ⟨scr5.set (4224 + 11 * mv.toNat + repl.toNat) cid,
              keep_set_mid 11 2 hmv_eq hk5 hrepl_2mv rfl rfl,
              replArr3_set_mid ha35 (p_reg_ge_base 11 11 rfl) (p_reg_lt_base 11 2 29 hrepl_2mv rfl),
              fun hne_rf => ?_, hm6⟩)
            have htr_s := htr_eq hne_rf
            refine ⟨fun l hl => ?_, fun l hl => ?_, fun u hu => ?_, fun u hu => ?_⟩
            · have hl2 := Nat.lt_of_lt_of_le hl (p_mul2_le hnv_le)
              by_cases hlr : l = repl.toNat
              · subst hlr; rw [← htr_s]
                simp only [ite_true, htr_ge, List.getElem?_set_self hi11_r, Option.getD_some]
              · simp only [hlr, ite_false]; rw [hne6 _ (p_same_ne hlr)
                  (p_reg_ne_lo 11 2 13 hl2 rfl) (p_reg_ne_lo 11 2 21 hl2 rfl)]; exact hw2.1 l hl
            · rw [hne6 (4224 + 45 * mv.toNat + l) (p_reg_ne_hi 11 2 45 hrepl_2mv rfl)
                (p_reg_ne_hi 13 8 45 hcid8 rfl) (p_reg_ne_hi 21 8 45 hcid8 rfl)]; exact hw2.2.1 l hl
            · rw [← htr_s]; simp only [show ¬ (tr.toNat < 8 * mv.toNat ∧ u = tr.toNat) from
                fun h => Nat.not_lt_of_ge htr_ge h.1, ite_false]
              by_cases huc : u = cid.toNat
              · subst huc; simp only [ite_true]
                rw [List.getElem?_set_ne (p_reg_ne_lo 11 2 13 hrepl_2mv rfl)]; dsimp only [scr5]
                rw [List.getElem?_set_self hi13, Option.getD_some]
              · simp only [huc, ite_false]
                rw [hne6 (4224 + 13 * mv.toNat + u) (p_reg_ne_hi 11 2 13 hrepl_2mv rfl)
                  (p_same_ne huc) (p_reg_ne_lo 13 8 21 hu rfl)]; exact hw2.2.2.1 u hu
            · by_cases huc : u = cid.toNat
              · subst huc; simp only [ite_true]
                rw [List.getElem?_set_ne (p_reg_ne_lo 11 2 21 hrepl_2mv rfl)]; dsimp only [scr5]
                rw [List.getElem?_set_ne (p_reg_ne_lo 13 8 21 hcid8 rfl),
                  List.getElem?_set_self hi21, Option.getD_some]
              · simp only [huc, ite_false]; rw [hne6 _ (p_reg_ne_hi 11 2 21 hrepl_2mv rfl)
                  (p_reg_ne_hi 13 8 21 hcid8 rfl) (p_same_ne huc)]; exact hw2.2.2.2 u hu
          · change tr.toNat < (mv4 <<< (1 : Nat)).toNat at htr_lt; rw [hmc2] at htr_lt
            have hi13_t := scr_reg_lt 13 8 htr_lt (hl5 ▸ hbge)
            refine scr_off_store_wp (scr_off_k_add_lt 13 hi13_t (hl5 ▸ hcap_lt)) hi13_t hm5
              fun m6 hm6 => ?_
            have hne6 : ∀ idx, idx ≠ 4224 + 13 * mv.toNat + tr.toNat →
                idx ≠ 4224 + 13 * mv.toNat + cid.toNat → idx ≠ 4224 + 21 * mv.toNat + cid.toNat →
                (scr5.set (4224 + 13 * mv.toNat + tr.toNat) cid)[idx]? = scrj2[idx]? :=
              fun _ h1 h2 h3 => by rw [List.getElem?_set_ne h1.symm]; dsimp only [scr5]
                                   rw [List.getElem?_set_ne h2.symm, List.getElem?_set_ne h3.symm]
            refine head_wp_jump rfl rfl (hJ3 m6 ⟨scr5.set (4224 + 13 * mv.toNat + tr.toNat) cid,
              keep_set_mid 13 8 hmv_eq hk5 htr_lt rfl rfl,
              replArr3_set_mid ha35 (p_reg_ge_base 11 13 rfl) (p_reg_lt_base 13 8 29 htr_lt rfl),
              fun hne_rf => ?_, hm6⟩)
            have htr_s := htr_eq hne_rf
            refine ⟨fun l hl => ?_, fun l hl => ?_, fun u hu => ?_, fun u hu => ?_⟩
            · have hl2 := Nat.lt_of_lt_of_le hl (p_mul2_le hnv_le)
              have hne_l := hne6 (4224 + 11 * mv.toNat + l) (p_reg_ne_lo 11 2 13 hl2 rfl)
                (p_reg_ne_lo 11 2 13 hl2 rfl) (p_reg_ne_lo 11 2 21 hl2 rfl)
              by_cases hlr : l = repl.toNat
              · subst hlr; rw [← htr_s]; simp only [ite_true, Nat.not_le_of_lt htr_lt, ite_false]
                have h1 := hw2.1 repl.toNat hrepl_lt; simp only [hne_rf, false_and, ite_false] at h1
                rw [hne_l]; exact h1
              · simp only [hlr, ite_false]; rw [hne_l]; exact hw2.1 l hl
            · rw [hne6 (4224 + 45 * mv.toNat + l) (p_reg_ne_hi 13 8 45 htr_lt rfl)
                (p_reg_ne_hi 13 8 45 hcid8 rfl) (p_reg_ne_hi 21 8 45 hcid8 rfl)]; exact hw2.2.1 l hl
            · rw [← htr_s]
              by_cases hut : u = tr.toNat
              · subst hut; simp only [htr_lt, true_and, ite_true, List.getElem?_set_self hi13_t,
                  Option.getD_some]
              · simp only [hut, and_false, ite_false]
                by_cases huc : u = cid.toNat
                · subst huc; simp only [ite_true]
                  rw [List.getElem?_set_ne (p_same_ne (Ne.symm hut))]; dsimp only [scr5]
                  rw [List.getElem?_set_self hi13, Option.getD_some]
                · simp only [huc, ite_false]
                  rw [hne6 (4224 + 13 * mv.toNat + u) (p_same_ne hut) (p_same_ne huc)
                    (p_reg_ne_lo 13 8 21 hu rfl)]; exact hw2.2.2.1 u hu
            · by_cases huc : u = cid.toNat
              · subst huc; simp only [ite_true]
                rw [List.getElem?_set_ne (p_reg_ne_lo 13 8 21 htr_lt rfl)]; dsimp only [scr5]
                rw [List.getElem?_set_ne (p_reg_ne_lo 13 8 21 hcid8 rfl),
                  List.getElem?_set_self hi21, Option.getD_some]
              · simp only [huc, ite_false]; rw [hne6 _ (p_reg_ne_hi 13 8 21 htr_lt rfl)
                  (p_reg_ne_hi 13 8 21 hcid8 rfl) (p_same_ne huc)]; exact hw2.2.2.2 u hu)
        (fun J2 hJ2 => ?_)
      have hl1 := hkj1.len; have hi45_f := scr_reg_lt 45 2 hflit_2mv (hl1 ▸ hbge)
      refine scr_off_load_wp (scr_off_k_add_lt 45 hi45_f (hl1 ▸ hcap_lt)) hi45_f hmj1 ?_
      have hwt_f_eq : scrj1[4224 + 45 * mv.toNat + flit.toNat]'hi45_f =
          scra[4224 + 45 * mv.toNat + flit.toNat]?.getD 0#32 := by
        rw [← Option.some_inj, ← List.getElem?_eq_getElem hi45_f, hwtj1 flit.toNat hflit,
          List.getElem?_eq_getElem (p_reg_lt_len 45 2 hflit_2mv (hla.symm ▸ hlen_scr) rfl),
          Option.getD_some]
      refine head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun hwt_eq => ?_) (fun hwt_ne => ?_)
      · have hwt_eq' : scra[4224 + 45 * mv.toNat + flit.toNat]?.getD 0#32 = cid := by
          rw [← hwt_f_eq]; exact beq_iff_eq.mp hwt_eq
        refine head_wp_add rfl rfl <| scr_ptr_wp (scr_off_k_add_lt 45 hi45_f (hl1 ▸ hcap_lt)) ?_
        refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun v => (v, ()))
          (fun v => v = if 2 * nc.toNat ≤ prev.toNat then 0xFFFFFFFF#32 else prev)
          (fun _ v hv => by
            rw [Blocks.get_here]; refine scr_store_at_wp hi45_f hmj1 fun m4 hm4 => ?_
            refine head_wp_jump rfl rfl (hJ2 m4 ⟨scrj1.set (4224 + 45 * mv.toNat + flit.toNat) v,
              keep_set_hi 45 hmv_eq hkj1 rfl,
              replArr3_set_wt ha3j1 (p_reg_ge_base 45 45 rfl) (p_reg_lt_base 45 2 47 hflit_2mv rfl),
              ⟨fun l hl => by rw [List.getElem?_set_ne (p_reg_ne_hi 11 2 45 (y := flit.toNat)
                (Nat.lt_of_lt_of_le hl (p_mul2_le hnv_le)) rfl)]; exact hwhj1 l hl,
              fun l hl => by
                by_cases hlf : l = flit.toNat
                · subst hlf
                  simp only [true_and, hwt_eq', ite_true, List.getElem?_set_self hi45_f,
                    Option.getD_some, hv]
                · simp only [hlf, false_and, ite_false]
                  rw [List.getElem?_set_ne (p_same_ne (Ne.symm hlf))]; exact hwtj1 l hl,
              fun u hu => by rw [List.getElem?_set_ne
                (p_reg_ne_hi 13 8 45 (y := flit.toNat) hu rfl)]; exact hwnj1 u hu,
              fun u hu => by rw [List.getElem?_set_ne (p_reg_ne_hi 21 8 45 hu rfl)]
                             exact hwbj1 u hu⟩, hm4⟩))
          (fun Jv hJv => by
            refine head_wp_shl_imm rfl rfl <| scr_jnz_uge (fun hge => ?_) (fun hlt => ?_)
            · change (nc <<< (1 : Nat)).toNat ≤ prev.toNat at hge; rw [hnc2] at hge
              exact head_wp_jump rfl rfl (hJv 0xFFFFFFFF#32 (by simp [hge]))
            · change prev.toNat < (nc <<< (1 : Nat)).toNat at hlt; rw [hnc2] at hlt
              exact head_wp_jump rfl rfl (hJv prev (by simp [Nat.not_le_of_lt hlt])))
      · have hwt_ne' : scra[4224 + 45 * mv.toNat + flit.toNat]?.getD 0#32 ≠ cid := by
          rw [← hwt_f_eq]; exact beq_eq_false_iff_ne.mp hwt_ne
        exact head_wp_jump rfl rfl (hJ2 mj1 ⟨scrj1, hkj1, ha3j1,
          ⟨hwhj1, fun l hl => by simp only [hwt_ne', and_false, ite_false]; exact hwtj1 l hl,
           hwnj1, hwbj1⟩, hmj1⟩))
    (fun J1 hJ1 => ?_)
  refine head_wp_shl_imm rfl rfl <| scr_jnz_uge (fun hge => ?_) (fun hlt => ?_)
  · change (nc <<< (1 : Nat)).toNat ≤ prev.toNat at hge; rw [hnc2] at hge
    have hi11_f := scr_reg_lt 11 2 hflit_2mv (hl3 ▸ hbge)
    refine scr_off_store_wp (scr_off_k_add_lt 11 hi11_f (hl3 ▸ hcap_lt)) hi11_f hm3 fun m4 hm4 => ?_
    refine head_wp_jump rfl rfl (hJ1 m4 ⟨_, keep_set_mid 11 2 hmv_eq hk3 hflit_2mv rfl rfl,
      replArr3_set_mid ha33 (p_reg_ge_base 11 11 rfl) (p_reg_lt_base 11 2 29 hflit_2mv rfl),
      fun l hl => by
        by_cases hlf : l = flit.toNat
        · subst hlf
          simp only [true_and, hge, ite_true, List.getElem?_set_self hi11_f, Option.getD_some]
        · simp only [hlf, false_and, ite_false]; rw [List.getElem?_set_ne (p_same_ne (Ne.symm hlf))]
          exact hscr3_lt47 _ (p_reg_lt_base 11 2 47 (Nat.lt_of_lt_of_le hl (p_mul2_le hnv_le)) rfl),
      fun l hl => by
        rw [List.getElem?_set_ne (p_reg_ne_lo 11 2 45 hflit_2mv rfl)]
        exact hscr3_lt47 _ (p_reg_lt_base 45 2 47 (Nat.lt_of_lt_of_le hl (p_mul2_le hnv_le)) rfl),
      fun u hu => by simp only [Nat.not_lt_of_ge hge, false_and, ite_false]
                     rw [List.getElem?_set_ne (p_reg_ne_lo 11 2 13 hflit_2mv rfl)]
                     exact hscr3_lt47 _ (p_reg_lt_base 13 8 47 hu rfl),
      fun u hu => by rw [List.getElem?_set_ne (p_reg_ne_lo 11 2 21 hflit_2mv rfl)]
                     exact hscr3_lt47 _ (p_reg_lt_base 21 8 47 hu rfl), hm4⟩)
  · change prev.toNat < (nc <<< (1 : Nat)).toNat at hlt; rw [hnc2] at hlt
    have hprev8 := p_lt_2nc_8mv hlt hnc_le; have hi13_p := scr_reg_lt 13 8 hprev8 (hl3 ▸ hbge)
    refine scr_off_store_wp (scr_off_k_add_lt 13 hi13_p (hl3 ▸ hcap_lt)) hi13_p hm3 fun m4 hm4 => ?_
    refine head_wp_jump rfl rfl (hJ1 m4 ⟨_, keep_set_mid 13 8 hmv_eq hk3 hprev8 rfl rfl,
      replArr3_set_mid ha33 (p_reg_ge_base 11 13 rfl) (p_reg_lt_base 13 8 29 hprev8 rfl),
      fun l hl => by
        have hl2 := Nat.lt_of_lt_of_le hl (p_mul2_le hnv_le)
        simp only [Nat.not_le_of_lt hlt, and_false, ite_false]
        rw [List.getElem?_set_ne (p_reg_ne_hi 11 2 13 hl2 rfl)]
        exact hscr3_lt47 _ (p_reg_lt_base 11 2 47 hl2 rfl),
      fun l hl => by
        rw [List.getElem?_set_ne (p_reg_ne_lo 13 8 45 hprev8 rfl)]
        exact hscr3_lt47 _ (p_reg_lt_base 45 2 47 (Nat.lt_of_lt_of_le hl (p_mul2_le hnv_le)) rfl),
      fun u hu => by
        by_cases hup : u = prev.toNat
        · subst hup
          simp only [hlt, true_and, ite_true, List.getElem?_set_self hi13_p, Option.getD_some]
        · simp only [hup, and_false, ite_false]; rw [List.getElem?_set_ne (p_same_ne (Ne.symm hup))]
          exact hscr3_lt47 _ (p_reg_lt_base 13 8 47 hu rfl),
      fun u hu => by rw [List.getElem?_set_ne (p_reg_ne_lo 13 8 21 hprev8 rfl)]
                     exact hscr3_lt47 _ (p_reg_lt_base 21 8 47 hu rfl), hm4⟩)

public theorem fidProp_repl_wp (Γ : Env) (Fr : Fa1Frame) (h : FullHdr) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [i32]) (X : XPost) (scr0 scra : List (BitVec 32))
    (mv4 flit cid prev next wsteps' other off sz c_id : BitVec 32)
    (ticks1 props' : BitVec 64) (J_loop : Cont [i64, i64, i32, i32, i32]) (ma : Mem 64)
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" (defKittenAddTicksSpecWith Fr))
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scr0) (h4214 : 4214 < scr0.length) :
    let mv := scr0[4214]'h4214
    let nv := scr0[4192]'(by have := fidK6BufOk_fit hok; omega)
    let nc := scr0[4193]'(by have := fidK6BufOk_fit hok; omega)
    let acap := scr0[4207]'(by have := fidK6BufOk_fit hok; omega)
    256 ≤ mv.toNat → mv.toNat ≤ 8192 → nv.toNat ≤ mv.toNat → nc.toNat ≤ 4 * mv.toNat →
    4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length →
    4224 + 47 * mv.toNat ≤ scr0.length → scr0.length < 2 ^ 30 →
    mv4.toNat = 4 * mv.toNat →
    flit.toNat < 2 * nv.toNat → cid.toNat < 2 * nc.toNat →
    c_id = cid >>> (1 : Nat) →
    next = scra[4224 + 13 * mv.toNat + cid.toNat]?.getD 0#32 →
    off = scra[4224 + 29 * mv.toNat + cid.toNat / 2]?.getD 0#32 →
    sz = scra[4224 + 33 * mv.toNat + cid.toNat / 2]?.getD 0#32 &&& 0xFFFF#32 →
    other =
      BitVec.ofNat 32 (dk6Lit scra (cid.toNat / 2) 0) ^^^
      BitVec.ofNat 32 (dk6Lit scra (cid.toNat / 2) 1) ^^^ flit →
    other.toNat < 2 * nv.toNat →
    2 ≤ sz.toNat → sz.toNat ≤ 65535 → off.toNat + sz.toNat ≤ acap.toNat →
    FidPropKeep scr0 mv.toNat scra →
    (DefK6Inv scr0 → PropWatchSem scr0 scra mv nc flit prev cid) →
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) ma →
    (∀ (scrb : List (BitVec 32)) (prev' : BitVec 32) (mb : Mem 64),
      FidPropKeep scr0 mv.toNat scrb →
      (DefK6Inv scr0 → PropWatchSem scr0 scrb mv nc flit prev' next) → scrb[4196]? = scra[4196]? →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb →
      wp Γ Q X (Expr.jump J_loop (Arg.var ticks1, Arg.var props', Arg.var prev',
        Arg.var next, Arg.var wsteps', ())) mb) →
    (∀ (scrb : List (BitVec 32)) (mb : Mem 64),
      FidPropKeep scr0 mv.toNat scrb →
      DefK6PropPost scr0 c_id scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb →
      Q (c_id, ()) mb) →
    wp Γ Q X (fidPropReplExpr h.scratch_buf hp mv mv4 nv nc flit cid prev next wsteps' other
      off sz c_id ticks1 props' J_loop) ma := by
  intro mv nv nc acap hmv_lo hmv_hi hnv_le hnc_le hlen_scr hbge hcap_lt hmv4
    hflit hcid hc_id hnext hoff hsz hoth_eq hother hsz_ge hsz_le hos_le hka hsema hma hJloop hQret
  have h4192 : 4192 < scr0.length := p_hdr_lt hlen_scr rfl
  have h4193 : 4193 < scr0.length := p_hdr_lt hlen_scr rfl
  have hmv_eq : scr0[fkhMaxV]?.getD 0#32 = mv := (scr_getElem_getD h4214).symm
  have hnv_eq : scr0[fkhNv]?.getD 0#32 = nv := (scr_getElem_getD h4192).symm
  have hnc_eq : scr0[fkhNc]?.getD 0#32 = nc := (scr_getElem_getD h4193).symm
  have hmva := fidPropKeep_mv hmv_eq hka
  have hnva : scra[fkhNv]?.getD 0#32 = nv := by rw [hka.lo fkhNv (by decide), hnv_eq]
  have hla := hka.len; have hmin := fidK6BufOk_min_len hok
  have hcid8 := p_lt_2nc_8mv hcid hnc_le
  have hother_2mv := Nat.lt_of_lt_of_le hother (p_mul2_le hnv_le)
  have h2nv_lt32 : 2 * nv.toNat < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (p_mul2_le (Nat.le_trans hnv_le hmv_hi)) (by decide)
  dsimp only [fidPropReplExpr]
  refine wp_join_state_pure (ts := [i32, i32, i32])
    (α := BitVec 32 × BitVec 32 × BitVec 32) (fun x => (x.1, x.2.1, x.2.2, ()))
    (fun x =>
      (x.2.1 = 4294967295#32 ∧ ∀ r, 2 ≤ r → r < sz.toNat →
          (scra[4224 + 47 * mv.toNat + off.toNat + r]?.getD 0#32).toNat < 2 * nv.toNat →
          scra[4224 + 9 * mv.toNat +
            (scra[4224 + 47 * mv.toNat + off.toNat + r]?.getD 0#32).toNat]?.getD 0#32 = 2#32) ∨
      (2 ≤ x.2.1.toNat ∧ x.2.1.toNat < sz.toNat ∧ x.2.2.toNat < 2 * nv.toNat ∧
        x.2.2 = scra[4224 + 47 * mv.toNat + off.toNat + x.2.1.toNat]?.getD 0#32 ∧
        scra[4224 + 9 * mv.toNat + x.2.2.toNat]?.getD 0#32 ≠ 2#32)) ?_ ?_
  · rintro _ ⟨_, ri, repl⟩ hcand; dsimp only at hcand; rw [Blocks.get_here]
    refine head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun hri_ne => ?_) (fun hri_eq => ?_)
    · rcases hcand with ⟨hbad, _⟩ | ⟨hri_ge, hri_lt, hrepl_lt, hrepl_eq, hrepl_nf⟩
      · exact absurd hbad (bne_iff_ne.mp hri_ne)
      exact fidProp_repl_move_wp Γ h hp R Q X scr0 scra mv mv4 nv nc acap flit cid prev next
        wsteps' other off sz ri repl ticks1 props' J_loop ma hmv_eq hnv_eq hmv_lo hmv_hi hnv_le
        hnc_le hlen_scr hbge hcap_lt hmv4 hflit hcid hnext hoff hsz hoth_eq hother hsz_ge hsz_le
        hos_le hri_ge hri_lt hrepl_lt hrepl_eq hrepl_nf hka hsema hma hJloop
    · have hri_eq' : ri = 4294967295#32 := bne_eq_false_iff_eq.mp hri_eq
      rcases hcand with ⟨_, htail⟩ | ⟨_, hri_lt, _, _, _⟩
      · have hi21 := scr_reg_lt 21 8 hcid8 (hla ▸ hbge)
        refine scr_off_store_wp (scr_off_k_add_lt 21 hi21 (hla ▸ hcap_lt)) hi21 hma fun m1 hm1 => ?_
        let scr1 := scra.set (4224 + 21 * mv.toNat + cid.toNat) other
        have hl1 : scr1.length = scr0.length := by rw [List.length_set, hla]
        have hk1 : FidPropKeep scr0 mv.toNat scr1 := keep_set_mid 21 8 hmv_eq hka hcid8 rfl rfl
        have hsem1 : DefK6Inv scr0 → PropWatchSem scr0 scr1 mv nc flit prev cid := fun hinv0 =>
          propWatchSem_wblit_ok hmva hmv_hi hnc_le (hnva ▸ hflit) hcid (hnva ▸ hother) (hsema hinv0)
        have h4196_1 : scr1[4196]? = scra[4196]? :=
          List.getElem?_set_ne (p_hdr_ne_reg (by decide)).symm
        have hi9 := scr_reg_lt 9 2 hother_2mv (hl1 ▸ hbge)
        refine scr_off_load_wp (scr_off_k_add_lt 9 hi9 (hl1 ▸ hcap_lt)) hi9 hm1 ?_
        let ov := scr1[4224 + 9 * mv.toNat + other.toNat]'hi9
        have hov_eq : ov = scra[4224 + 9 * mv.toNat + other.toNat]?.getD 0#32 := by
          dsimp only [ov, scr1]
          rw [List.getElem_set_ne (p_reg_ne_hi 9 2 21 hother_2mv rfl), scr_getElem_getD]
        have hcid_lt_a : cid.toNat / 2 < (scra[fkhNc]?.getD 0#32).toNat := by
          have h1 := hka.nc_le; rw [hnc_eq] at h1; exact Nat.lt_of_lt_of_le (p_div2_lt hcid) h1
        have htail_sem : DefK6Inv scr0 → ∀ r, 2 ≤ r → r < dk6Sz scra (cid.toNat / 2) →
              scra[4224 + 9 * mv.toNat + dk6Lit scra (cid.toNat / 2) r]?.getD 0#32 = 2#32 :=
          fun hinv0 r hr1 hr2 => by
            have hsz_dk : dk6Sz scra (cid.toNat / 2) = sz.toNat := by
              dsimp only [dk6Sz, dk6Meta]; rw [hmva, ← hsz]
            have hoff_dk : dk6Off scra (cid.toNat / 2) = off.toNat := by
              dsimp only [dk6Off]; rw [hmva, ← hoff]
            have hlr_lt :=
              ((propWatchSem_inv (hsema hinv0)).1.2.1.2.2.1 (cid.toNat / 2) hcid_lt_a).2.1 r hr2
            rw [hnva] at hlr_lt
            have hlit_d : dk6Lit scra (cid.toNat / 2) r =
                (scra[4224 + 47 * mv.toNat + off.toNat + r]?.getD 0#32).toNat := by
              dsimp only [dk6Lit]; rw [hmva, hoff_dk]
            rw [hlit_d] at hlr_lt ⊢; exact htail r hr1 (hsz_dk ▸ hr2) hlr_lt
        refine scr_jnz_eq_imm (fun hov2 => ?_) (fun _ => ?_)
        · refine head_wp_sext rfl (by decide) <| head_wp_lshr rfl rfl <|
            head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
          refine fidProp_call_add_ticks hTicks hmv_eq hFr hmin hm1 hk1 fun tk' mb hkb _ hmb => ?_
          refine hQret _ mb hkb (fun hinv0 => ?_) hmb
          have hsem0 := hsema hinv0; have hsem1' := hsem1 hinv0
          have ⟨hinv_tk, horig_tk⟩ :=
            dk6_inv_of_set_ticks (tk := tk') hk1.buf (propWatchSem_inv hsem1').1
          have hconf := propWatchSem_long_conflict hmva hnc_le (hnva ▸ hflit) hcid hoth_eq
            (hnva ▸ hother) (by rw [← hov_eq]; exact hov2) (htail_sem hinv0) hsem0
          refine ⟨hinv_tk, dk6_origPres_trans (propWatchSem_inv hsem1').2 horig_tk, fun _ => ?_⟩
          rw [hc_id]
          have hhdr_1 : ∀ i, i < 4224 → i ≠ fkhTicks → (scr1.set fkhTicks tk')[i]? = scra[i]? :=
            fun i hi hnt => by
              rw [List.getElem?_set_ne hnt.symm]; dsimp only [scr1]
              rw [List.getElem?_set_ne (p_hdr_ne_reg hi).symm]
          have hmv_eq_1 := hhdr_1 fkhMaxV (by decide) (by decide)
          have hsz_1 : dk6Sz (scr1.set fkhTicks tk') (cid >>> (1 : Nat)).toNat =
              dk6Sz scra (cid >>> (1 : Nat)).toNat := by
            dsimp only [dk6Sz, dk6Meta]
            rw [hmv_eq_1, hmva, List.getElem?_set_ne (p_hdr_ne_reg (by decide))]
            dsimp only [scr1]; rw [List.getElem?_set_ne (p_reg_ne_lo 21 8 33 hcid8 rfl)]
          have hlit_1 : ∀ k, dk6Lit (scr1.set fkhTicks tk') (cid >>> (1 : Nat)).toNat k =
              dk6Lit scra (cid >>> (1 : Nat)).toNat k := fun k => by
            dsimp only [dk6Lit, dk6Off]
            have h29 : (scr1.set fkhTicks tk')[4224 + 29 * mv.toNat + (cid >>> (1 : Nat)).toNat]? =
                scra[4224 + 29 * mv.toNat + (cid >>> (1 : Nat)).toNat]? := by
              rw [List.getElem?_set_ne (p_hdr_ne_reg (by decide))]
              exact List.getElem?_set_ne (p_reg_ne_lo 21 8 29 hcid8 rfl)
            rw [hmv_eq_1, hmva, h29,
              List.getElem?_set_ne (Nat.add_assoc _ _ _ ▸ p_hdr_ne_reg (by decide))]
            dsimp only [scr1]
            rw [List.getElem?_set_ne (p_ne_ar2_of_lt47 (p_reg_lt_base 21 8 47 hcid8 rfl))]
          refine ⟨by rw [hhdr_1 fkhNc (by decide) (by decide)]; exact hconf.1, fun k hk => ?_⟩
          rw [hsz_1] at hk; obtain ⟨i, hi, heq⟩ := hconf.2 k hk
          refine ⟨i, by rw [hhdr_1 fkhTrlEnd (by decide) (by decide)]; exact hi, ?_⟩
          have hte_le := (propWatchSem_inv hsem0).1.2.2.2.2.1.1; rw [hnva] at hte_le
          have hi1 := p_mul1 (Nat.lt_of_lt_of_le hi (Nat.le_trans hte_le hnv_le))
          rw [hmv_eq, hlit_1 k, List.getElem?_set_ne (p_hdr_ne_reg (by decide)),
            List.getElem?_set_ne (p_reg_ne_hi 5 1 21 hi1 rfl)]; exact heq
        · refine wp_join0 (fun mj => ∃ scrb, FidPropKeep scr0 mv.toNat scrb ∧
              (DefK6Inv scr0 → PropWatchSem scr0 scrb mv nc flit cid next) ∧
              scrb[4196]? = scra[4196]? ∧
              (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mj)
            (fun _ mj hj => by
              rcases hj with ⟨scrb, hkb, hsemb, h4196b, hmj⟩
              rw [Blocks.get_here]; exact hJloop scrb cid mj hkb hsemb h4196b hmj)
            (fun Js hJs => ?_)
          have hnext_1 : next = scr1[4224 + 13 * mv.toNat + cid.toNat]?.getD 0#32 := by
            dsimp only [scr1]
            rw [List.getElem?_set_ne (p_reg_ne_hi 13 8 21 hcid8 rfl)]; exact hnext
          refine scr_jnz_eq_imm (fun hov0 => ?_) (fun _ => head_wp_jump rfl rfl (hJs m1 ⟨scr1, hk1,
            fun hinv0 => propWatchSem_step_keep (fidPropKeep_mv hmv_eq hk1) hmv_hi hnc_le
              hcid hnext_1 (hsem1 hinv0), h4196_1, hm1⟩))
          refine fidProp_call_assign hAssign hmv_eq hFr hm1 hk1
            fun scrb mb hkb hfr hsem_a h4196_b hmb => ?_
          refine head_wp_jump rfl rfl
            (hJs mb ⟨scrb, hkb, fun hinv0 => ?_, h4196_b.trans h4196_1, hmb⟩)
          have hsem1' := hsem1 hinv0; have hmv1 := fidPropKeep_mv hmv_eq hk1
          have hnv1 : scr1[fkhNv]?.getD 0#32 = nv := by rw [hk1.lo fkhNv (by decide), hnv_eq]
          have hpre1 : DefK6AssignPre scr1 other c_id := by
            rw [hc_id]
            refine propWatchSem_long_assign_pre hmv1 hnc_le (hnv1 ▸ hflit) hcid ?_ (hnv1 ▸ hother)
              (by rw [List.getElem?_eq_getElem hi9, Option.getD_some]; exact hov0) ?_ hsem1'
            · dsimp only [dk6Lit, dk6Off] at hoth_eq ⊢; rw [hmva] at hoth_eq; rw [hmv1]
              dsimp only [scr1]
              rw [List.getElem?_set_ne (p_reg_ne_lo 21 8 29 hcid8 rfl),
                List.getElem?_set_ne (p_ne_ar2_of_lt47 (p_reg_lt_base 21 8 47 hcid8 rfl)),
                List.getElem?_set_ne (p_ne_ar2_of_lt47 (p_reg_lt_base 21 8 47 hcid8 rfl))]
              exact hoth_eq
            · intro r hr1 hr2
              have hsz1 : dk6Sz scr1 (cid.toNat / 2) = dk6Sz scra (cid.toNat / 2) := by
                dsimp only [dk6Sz, dk6Meta]; rw [hmv1, hmva]; dsimp only [scr1]
                rw [List.getElem?_set_ne (p_reg_ne_lo 21 8 33 hcid8 rfl)]
              have hlit1 : dk6Lit scr1 (cid.toNat / 2) r = dk6Lit scra (cid.toNat / 2) r := by
                dsimp only [dk6Lit, dk6Off]; rw [hmv1, hmva]; dsimp only [scr1]
                rw [List.getElem?_set_ne (p_reg_ne_lo 21 8 29 hcid8 rfl),
                  List.getElem?_set_ne (p_ne_ar2_of_lt47 (p_reg_lt_base 21 8 47 hcid8 rfl))]
              rw [hsz1] at hr2; rw [hlit1]
              have hlr_lt :=
                ((propWatchSem_inv (hsema hinv0)).1.2.1.2.2.1 (cid.toNat / 2) hcid_lt_a).2.1 r hr2
              rw [hnva] at hlr_lt; dsimp only [scr1]
              rw [List.getElem?_set_ne
                (p_reg_ne_hi 9 2 21 (Nat.lt_of_lt_of_le hlr_lt (p_mul2_le hnv_le)) rfl)]
              exact htail_sem hinv0 r hr1 hr2
          have ⟨hinvb, hvals_nz⟩ := hsem_a hpre1
          have hsem_b := propWatchSem_assign_step hmv1 (hnv1 ▸ hflit) hsem1' hfr hinvb hvals_nz
          have hnext_b : next = scrb[4224 + 13 * mv.toNat + cid.toNat]?.getD 0#32 := by
            have h1 := hfr.2.2.2.2.2.2.1 (4224 + 13 * mv.toNat + cid.toNat)
              (p_reg_lt_len 13 8 hcid8 (hl1.symm ▸ hlen_scr) rfl)
            rw [hmv1] at h1
            rw [h1 (p_reg_ge_base 11 13 rfl) (p_reg_lt_base 13 8 29 hcid8 rfl)]; exact hnext_1
          exact propWatchSem_step_keep (fidPropKeep_mv hmv_eq hkb) hmv_hi hnc_le hcid hnext_b hsem_b
      · rw [hri_eq'] at hri_lt; change 4294967295 < sz.toNat at hri_lt
        exact absurd (Nat.lt_of_lt_of_le hri_lt (Nat.le_trans hsz_le (by decide))) (Nat.lt_irrefl _)
  · intro Js hJs
    refine wp_loop_group (ts := [i32])
      (fun rem p mi => mi = ma ∧ 2 ≤ p.fst.toNat ∧ p.fst.toNat ≤ sz.toNat ∧
        rem = sz.toNat - p.fst.toNat ∧ ∀ r, 2 ≤ r → r < p.fst.toNat →
          (scra[4224 + 47 * mv.toNat + off.toNat + r]?.getD 0#32).toNat < 2 * nv.toNat →
          scra[4224 + 9 * mv.toNat +
            (scra[4224 + 47 * mv.toNat + off.toNat + r]?.getD 0#32).toNat]?.getD 0#32 = 2#32)
      ?_ (fun L3 hL3 => head_wp_jump rfl rfl (hL3 (sz.toNat - 2) (2#32, ()) ma
        ⟨rfl, by decide, hsz_ge, rfl,
          fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)⟩))
    rintro L3 rem ⟨r_i, ⟨⟩⟩ mi hL3 ⟨hmi_eq, hri_ge, hri_le, hrem, hprev_all⟩
    subst mi; subst hrem; rw [Blocks.get_here]
    refine scr_jnz_ult (fun hri_lt => ?_) (fun hri_ge_sz => ?_)
    · change r_i.toNat < sz.toNat at hri_lt
      have hri1 := scr_bv32_add1 (Nat.lt_of_le_of_lt hri_lt (Nat.lt_of_le_of_lt hsz_le (by decide)))
      have hari_lt0 : 4224 + 47 * mv.toNat + off.toNat + r_i.toNat < scr0.length :=
        Nat.add_assoc _ _ _ ▸ p_ar_lt_len
          (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hri_lt _) hos_le) hlen_scr
      have hari_lt : 4224 + 47 * mv.toNat + off.toNat + r_i.toNat < scra.length :=
        hla.symm ▸ hari_lt0
      refine scr_add2_load_wp (scr_off_k_add2 (mv := mv) (a := off) (b := r_i) 47
          (Nat.lt_trans hari_lt0 (Nat.lt_trans hcap_lt (by decide)))) hari_lt hma ?_
      let rl := scra[4224 + 47 * mv.toNat + off.toNat + r_i.toNat]'hari_lt
      refine wp_join0 (fun mi' => mi' = ma ∧
          (rl.toNat < 2 * nv.toNat → scra[4224 + 9 * mv.toNat + rl.toNat]?.getD 0#32 = 2#32))
        (fun _ mi' hj4 => by
          rcases hj4 with ⟨hmi', hrl_f⟩; subst mi'; rw [Blocks.get_here]
          refine head_wp_add rfl rfl <| head_wp_jump rfl rfl (hL3 (sz.toNat - (r_i + 1#32).toNat)
            (r_i + 1#32, ()) ma (hri1.symm ▸ Nat.sub_lt_sub_left hri_lt (Nat.lt_succ_self _))
            ⟨rfl, hri1.symm ▸ Nat.le_succ_of_le hri_ge, hri1.symm ▸ hri_lt, rfl,
              fun r hr1 hr2 hlt => ?_⟩)
          rw [hri1] at hr2
          by_cases hrr : r < r_i.toNat
          · exact hprev_all r hr1 hrr hlt
          · rw [p_eq_of_lt_succ hr2 hrr] at hlt ⊢
            rw [List.getElem?_eq_getElem hari_lt, Option.getD_some] at hlt ⊢; exact hrl_f hlt)
        (fun J4 hJ4 => ?_)
      refine head_wp_shl_imm rfl rfl <| scr_jnz_ult (fun hrl_sh => ?_) (fun hrl_ge => ?_)
      · change rl.toNat < (nv <<< (1 : Nat)).toNat at hrl_sh
        rw [scr_bv32_shl1_nat h2nv_lt32] at hrl_sh
        have hi9_r := scr_reg_lt 9 2 (Nat.lt_of_lt_of_le hrl_sh (p_mul2_le hnv_le)) (hla ▸ hbge)
        refine scr_off_load_wp (scr_off_k_add_lt 9 hi9_r (hla ▸ hcap_lt)) hi9_r hma ?_
        refine head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun hne2 => ?_) (fun heq2 => ?_)
        · exact head_wp_jump rfl rfl (hJs (r_i, r_i, rl) (Or.inr ⟨hri_ge, hri_lt, hrl_sh,
            scr_getElem_getD hari_lt,
            by rw [List.getElem?_eq_getElem hi9_r, Option.getD_some]; exact bne_iff_ne.mp hne2⟩))
        · exact head_wp_jump rfl rfl (hJ4 ma ⟨rfl, fun _ => by
            rw [List.getElem?_eq_getElem hi9_r, Option.getD_some]
            exact bne_eq_false_iff_eq.mp heq2⟩)
      · change (nv <<< (1 : Nat)).toNat ≤ rl.toNat at hrl_ge
        rw [scr_bv32_shl1_nat h2nv_lt32] at hrl_ge
        exact head_wp_jump rfl rfl (hJ4 ma ⟨rfl, fun h => absurd h (Nat.not_lt_of_ge hrl_ge)⟩)
    · change sz.toNat ≤ r_i.toNat at hri_ge_sz
      have hri_eq := Nat.le_antisymm hri_le hri_ge_sz
      exact head_wp_jump rfl rfl (hJs (r_i, 4294967295#32, 0#32)
        (Or.inl ⟨rfl, fun r hr1 hr2 hlt => hprev_all r hr1 (hri_eq.symm ▸ hr2) hlt⟩))

end LeanQbe.T.Examples.Kissat.Proofs.Definition
