/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Spec.Definition
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1PropHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb

/-!
# Helpers for `kissat_def_kitten_analyze` — Part 1 (`Proofs.Definition.Fa1AnalyzeHelpers`)

Provides:
1. Frame-parameterized specs `defKitten{AnaCl,Backtrack,Mtf,Watch,Analyze}SpecWith`.
2. `FidAnaInv`, `FidAnaPost`, 1UIP semantic invariants (`AnaResSem`, `AnaPostResSem`,
   `AnaReadySem`), and `DefK6Inv` commit/unit-push/watch/backtrack/assign lemmas (`D7c`, `D7e`).
3. Callee call wrappers and `fidAnaCommitExpr` / `fidAna_commit_wp`.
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
open LeanQbe.T.Examples.Kissat.Ref

/-! ## 0. Pure `Nat` & Scratch-Region Micro-Kit -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem n_lt_d {a b c : Nat} (h : a < b) (hd : decide (b ≤ c) = true) : a < c :=
  Nat.lt_of_lt_of_le h (d_true hd)
private theorem n_ne_lt_d {a b c : Nat} (h : a < b) (hd : decide (b ≤ c) = true) : a ≠ c :=
  Nat.ne_of_lt (n_lt_d h hd)
private theorem n_ne_gt_d {a b c : Nat} (h : b ≤ c) (hd : decide (a < b) = true) : c ≠ a :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (d_true hd) h)
private theorem n_eq_of_lt_succ {a b : Nat} (h1 : a < b + 1) (h2 : ¬ a < b) : a = b :=
  Nat.le_antisymm (Nat.le_of_lt_succ h1) (Nat.le_of_not_lt h2)
private theorem n_div2_lt {l n : Nat} (h : l < 2 * n) : l / 2 < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm 2 n ▸ h)
private theorem n_mul2_le {a b : Nat} (h : a ≤ b) : 2 * a ≤ 2 * b := Nat.mul_le_mul_left 2 h
private theorem n_sub_succ_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self a)
private theorem n_eq_mul2_or (l : Nat) : l = 2 * (l / 2) ∨ l = 2 * (l / 2) + 1 := by
  have hd := (Nat.div_add_mod l 2).symm
  rcases Nat.mod_two_eq_zero_or_one l with hm | hm <;> rw [hm] at hd
  · exact Or.inl (hd.trans (Nat.add_zero _))
  · exact Or.inr hd
private theorem n_lt_u32 {a len : Nat} (ha : a < len) (hl : len < 2 ^ 30) : a < 2 ^ 32 :=
  Nat.lt_trans ha (Nat.lt_trans hl (d_true (p := 2 ^ 30 < 2 ^ 32) rfl))
private theorem n_succ_lt_u32 (c : Nat) {a mv : Nat} (ha : a < c * mv) (hmv : mv ≤ 8192)
    (hc : decide (c * 8192 < 2 ^ 32) = true) : a + 1 < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_left c hmv)))
    (d_true hc)
private theorem k_mul1 {a b : Nat} (h : a < b) : a < 1 * b := (Nat.one_mul b).symm ▸ h
private theorem k_hdr_lt {i mv acap len : Nat} (hfit : 4224 + 47 * mv + acap ≤ len)
    (hi : decide (i < 4224) = true) : i < len :=
  Nat.lt_of_lt_of_le (d_true hi)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hfit))
private theorem k_hdr_lt_kbase {i a : Nat} (hi : i < 4224) : i < 4224 + a :=
  Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)
private theorem k_hdr_ne_reg {i a b : Nat} (hi : i < 4224) : i ≠ 4224 + a + b :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
private theorem k_hdr_ne_add {i a b : Nat} (hi : decide (i < 4224) = true) : 4224 + a + b ≠ i :=
  (k_hdr_ne_reg (d_true hi)).symm
private theorem k_hdr_ne_base {i a : Nat} (hi : decide (i < 4224) = true) : 4224 + a ≠ i :=
  n_ne_gt_d (Nat.le_add_right 4224 a) hi
private theorem k_base_le_base (k1 k2 : Nat) {mv : Nat} (hk : decide (k1 ≤ k2) = true) :
    4224 + k1 * mv ≤ 4224 + k2 * mv :=
  Nat.add_le_add_left (Nat.mul_le_mul_right mv (d_true hk)) 4224
private theorem k_reg_ge_base (k1 k2 : Nat) {mv x : Nat} (hk : decide (k1 ≤ k2) = true) :
    4224 + k1 * mv ≤ 4224 + k2 * mv + x :=
  Nat.le_trans (k_base_le_base k1 k2 hk) (Nat.le_add_right _ _)
private theorem k_reg_lt_base (k1 c1 k2 : Nat) {mv x : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x < 4224 + k2 * mv := by
  have h1 : (k1 + c1) * mv ≤ k2 * mv := Nat.mul_le_mul_right mv (d_true hk)
  rw [Nat.add_mul] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _)
    (Nat.add_assoc 4224 (k1 * mv) (c1 * mv) ▸ Nat.add_le_add_left h1 4224)
private theorem k_reg_lt_reg (k1 c1 k2 : Nat) {mv x y : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x < 4224 + k2 * mv + y :=
  Nat.lt_of_lt_of_le (k_reg_lt_base k1 c1 k2 hx hk) (Nat.le_add_right _ _)
private theorem k_reg_lt_len (k c : Nat) {mv x acap len : Nat} (hx : x < c * mv)
    (hfit : 4224 + 47 * mv + acap ≤ len) (hk : decide (k + c ≤ 47) = true) :
    4224 + k * mv + x < len := Nat.lt_of_lt_of_le (k_reg_lt_reg k c 47 hx hk) hfit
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
private theorem k_ar_lt_len {mv x acap len : Nat} (hx : x < acap)
    (hfit : 4224 + 47 * mv + acap ≤ len) : 4224 + 47 * mv + x < len :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _) hfit
private theorem k_ar2_lt_len {mv x y acap len : Nat} (hxy : x + y < acap)
    (hfit : 4224 + 47 * mv + acap ≤ len) : 4224 + 47 * mv + x + y < len :=
  Nat.add_assoc (4224 + 47 * mv) x y ▸ k_ar_lt_len hxy hfit
private theorem k_ar3_lt_len {mv x y z acap len : Nat} (hxyz : x + y + z < acap)
    (hfit : 4224 + 47 * mv + acap ≤ len) : 4224 + 47 * mv + x + y + z < len := by
  rw [Nat.add_assoc (4224 + 47 * mv) x y, Nat.add_assoc (4224 + 47 * mv) (x + y) z]
  exact k_ar_lt_len hxyz hfit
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

/-! ## 1. Frame-Parameterized Specs -/

@[expose] public def defKittenAnaClSpecWith (Fr : Fa1Frame) : Spec [i64, i32, i32] [] :=
  fun (hp, cid, skip_v, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧ Fr hp h scr.length R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < scr.length,
          idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
          (idx < 4224 + 6 * mv ∨ 4224 + 9 * mv ≤ idx) →
          (idx < 4224 + 43 * mv ∨ 4224 + 45 * mv ≤ idx) →
          scr'[idx]? = scr[idx]?) →
        DefK6AnaClPost scr cid skip_v scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

@[expose] public def fa1KittenBacktrackSpecWith (Fr : Fa1Frame) : Spec [i64, i32] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧ Fr hp h scr.length R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < scr.length,
          (idx < 4195 ∨ (4199 ≤ idx ∧ idx < 4202) ∨ (4203 ≤ idx ∧ idx < 4224) ∨
            (4224 + 2 * mv ≤ idx ∧ idx < 4224 + 9 * mv) ∨ 4224 + 11 * mv ≤ idx) →
          scr'[idx]? = scr[idx]?) →
        DefK6BtPost scr target_lvl scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

@[expose] public def defKittenMtfSpecWith (Fr : Fa1Frame) : Spec [i64, i32] [] :=
  fun (hp, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧ Fr hp h scr.length R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < scr.length,
          (idx < 4200 ∨ idx = 4202 ∨ (4204 ≤ idx ∧ idx < 4224 + 2 * mv) ∨
            4224 + 5 * mv ≤ idx) →
          scr'[idx]? = scr[idx]?) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

@[expose] public def defKittenWatchSpecWith (Fr : Fa1Frame) :
    Spec [i64, i32, i32, i32, i32] [] :=
  fun (hp, cid, l0, l1, sz, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧ Fr hp h scr.length R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < scr.length,
          (idx < 4224 + 11 * mv ∨
            (4224 + 29 * mv ≤ idx ∧ idx < 4224 + 45 * mv) ∨ 4224 + 47 * mv ≤ idx) →
          scr'[idx]? = scr[idx]?) →
        DefK6WatchPost scr cid l0 l1 sz scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

@[expose] public def fa1KittenAnalyzeSpecWith (Fr : Fa1Frame) : Spec [i64, i32] [.bool] :=
  fun (hp, confl_cid, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧ Fr hp h scr.length R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
        FidK6BufOk scr' → scr'.length = scr.length →
        (∀ i < 4193, scr'[i]? = scr[i]?) →
        scr'[fkhOrigNc]? = scr[fkhOrigNc]? →
        (scr[fkhNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat →
        (∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
          scr'[4224 + 37 * mv + cid]? = scr[4224 + 37 * mv + cid]?) →
        scr'[fkhIncons]? = scr[fkhIncons]? → scr'[fkhTickLim]? = scr[fkhTickLim]? →
        scr'[fkhAcap]? = scr[fkhAcap]? →
        scr'[fkhPhase]? = scr[fkhPhase]? → scr'[fkhMaxV]? = scr[fkhMaxV]? →
        scr'[fkhMaxCl]? = scr[fkhMaxCl]? → scr'[fkhMaxOrig]? = scr[fkhMaxOrig]? →
        DefK6AnaPost scr confl_cid scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ok, ()) m'

public theorem defKittenAnalyzeSpec_le_with :
    defKittenAnalyzeSpec.Le (fa1KittenAnalyzeSpecWith (fun _ _ _ _ => True)) := by
  rintro _ _ _ _ ⟨h, scr, R, hok, hm, hQ⟩; exact ⟨h, scr, R, hok, trivial, hm, hQ⟩

/-! ## 2. Frame Predicates & 1UIP Semantic Invariants -/

@[expose] public def FidAnaInv (scr0 : List (BitVec 32)) (mv : Nat) (scr : List (BitVec 32)) :
    Prop :=
  scr.length = scr0.length ∧
  (∀ i, i < 4195 → scr[i]? = scr0[i]?) ∧
  scr[4199]? = scr0[4199]? ∧
  (∀ i, 4205 ≤ i → i < 4208 → scr[i]? = scr0[i]?) ∧
  scr[4211]? = scr0[4211]? ∧
  (∀ i, 4213 ≤ i → i < 4224 → scr[i]? = scr0[i]?) ∧
  (∀ i, 4224 + 29 * mv ≤ i → i < 4224 + 43 * mv → scr[i]? = scr0[i]?)

@[expose] public def FidAnaPost (scr0 : List (BitVec 32)) (mv : Nat) (scr : List (BitVec 32)) :
    Prop :=
  scr.length = scr0.length ∧
  (∀ i, i < 4193 → scr[i]? = scr0[i]?) ∧
  scr[4194]? = scr0[4194]? ∧
  (scr0[4193]?.getD 0#32).toNat ≤ (scr[4193]?.getD 0#32).toNat ∧
  (∀ cid < (scr0[4193]?.getD 0#32).toNat,
    scr[4224 + 37 * mv + cid]? = scr0[4224 + 37 * mv + cid]?) ∧
  scr[4199]? = scr0[4199]? ∧ scr[4205]? = scr0[4205]? ∧
  scr[4207]? = scr0[4207]? ∧
  scr[4213]? = scr0[4213]? ∧ scr[4214]? = scr0[4214]? ∧
  scr[4215]? = scr0[4215]? ∧ scr[4216]? = scr0[4216]?

/-- Resolution frontier entailment at trail cursor `idx`: every model of `o_res[0..nres)`
satisfies the negated literal of some marked trail variable at level `< clvl`
or position `< idx`. -/
@[expose] public def AnaResEntails (scr : List (BitVec 32)) (idx : Nat) : Prop :=
  let mv := (scr[fkhMaxV]?.getD 0#32).toNat
  let nv := (scr[fkhNv]?.getD 0#32).toNat
  let clvl := (scr[fkhLvl]?.getD 0#32).toNat
  let te := (scr[fkhTrlEnd]?.getD 0#32).toNat
  let nres := (scr[fkhNres]?.getD 0#32).toNat
  nres ≤ 2 * mv →
  ∀ β : Nat → Bool,
    (∀ r < nres, dk6Sat β scr (scr[4224 + 43 * mv + r]?.getD 0#32).toNat) →
    ∃ j < te,
      let tl := (scr[4224 + 5 * mv + j]?.getD 0#32).toNat
      let v := tl / 2
      v < nv ∧ (scr[4224 + 6 * mv + v]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
      ((scr[4224 + v]?.getD 0#32).toNat < clvl ∨ j < idx) ∧
      evalLitVal β (tl ^^^ 1) = true

/-- Combined structural + entailment invariant during the 1UIP resolution loop. -/
@[expose] public def AnaResSem (scr0 scra : List (BitVec 32)) (idx : Nat) : Prop :=
  DefK6AnaInv scra idx ∧ DefK6OrigPres scr0 scra ∧ AnaResEntails scra idx

/-- Semantic invariant at exit of the resolution loop (before unmarking `o_ana[0..nana)`). -/
@[expose] public def AnaPostResSem (scr0 scra : List (BitVec 32)) (uip : BitVec 32) : Prop :=
  let mv := (scra[fkhMaxV]?.getD 0#32).toNat
  let nv := (scra[fkhNv]?.getD 0#32).toNat
  let nc := (scra[fkhNc]?.getD 0#32).toNat
  let clvl := (scra[fkhLvl]?.getD 0#32).toNat
  let te := (scra[fkhTrlEnd]?.getD 0#32).toNat
  let nana := (scra[fkhNana]?.getD 0#32).toNat
  let nkl := (scra[fkhNkl]?.getD 0#32).toNat
  let nres := (scra[fkhNres]?.getD 0#32).toNat
  DefK6ClausesOk scra ∧ DefK6UnitsOk scra ∧ DefK6WatchesOk scra ∧ DefK6TrailOk scra ∧
  DefK6OrigPres scr0 scra ∧ 0 < clvl ∧ nana ≤ nv ∧ 1 ≤ nkl ∧
  (∀ ai < nana, (scra[4224 + 7 * mv + ai]?.getD 0#32).toNat < nv) ∧
  (∀ i j, i < j → j < nana →
    scra[4224 + 7 * mv + i]?.getD 0#32 ≠ scra[4224 + 7 * mv + j]?.getD 0#32) ∧
  (∀ v < nv, (scra[4224 + 6 * mv + v]?.getD 0#32 &&& 2#32) ≠ 0#32 ↔
    ∃ ai < nana, (scra[4224 + 7 * mv + ai]?.getD 0#32).toNat = v) ∧
  (nres ≤ 2 * mv → ∀ r < nres, (scra[4224 + 43 * mv + r]?.getD 0#32).toNat < nc) ∧
  (uip ≠ 0xFFFFFFFF#32 →
    uip.toNat < 2 * nv ∧
    (scra[4224 + uip.toNat / 2]?.getD 0#32).toNat = clvl ∧
    (nkl ≤ mv →
      (∀ k, 1 ≤ k → k < nkl →
        let l := (scra[4224 + 8 * mv + k]?.getD 0#32).toNat
        l < 2 * nv ∧ (scra[4224 + l / 2]?.getD 0#32).toNat < clvl ∧
        ∃ j < te, (scra[4224 + 5 * mv + j]?.getD 0#32).toNat = l ^^^ 1) ∧
      (nres ≤ 2 * mv → ∀ β : Nat → Bool,
        (∀ r < nres, dk6Sat β scra (scra[4224 + 43 * mv + r]?.getD 0#32).toNat) →
        evalLitVal β uip.toNat = true ∨
        ∃ k, 1 ≤ k ∧ k < nkl ∧
          evalLitVal β (scra[4224 + 8 * mv + k]?.getD 0#32).toNat = true)))

/-- Semantic invariant right before `fidAnaCommitExpr` (flags clean, `o_kl[0] = uip`, `jlvl`
computed, MTF + `add_ticks(1)` done). -/
@[expose] public def AnaReadySem (scr0 scra : List (BitVec 32))
    (uip jlvl nkl nres : BitVec 32) : Prop :=
  let mv := (scra[fkhMaxV]?.getD 0#32).toNat
  let nv := (scra[fkhNv]?.getD 0#32).toNat
  let nc := (scra[fkhNc]?.getD 0#32).toNat
  let clvl := (scra[fkhLvl]?.getD 0#32).toNat
  let te := (scra[fkhTrlEnd]?.getD 0#32).toNat
  DefK6Inv scra ∧ DefK6OrigPres scr0 scra ∧
  uip.toNat < 2 * nv ∧ jlvl.toNat < clvl ∧
  (scra[4224 + uip.toNat / 2]?.getD 0#32).toNat = clvl ∧
  (jlvl = 0#32 ∨
    ∃ i < te, scra[4224 + (scra[4224 + 5 * mv + i]?.getD 0#32).toNat / 2]?.getD 0#32 = jlvl) ∧
  scra[4224 + 8 * mv]?.getD 0#32 = uip ∧
  (∀ k < nkl.toNat, (scra[4224 + 8 * mv + k]?.getD 0#32).toNat < 2 * nv) ∧
  (∀ k, 1 ≤ k → k < nkl.toNat →
    let l := (scra[4224 + 8 * mv + k]?.getD 0#32).toNat
    (scra[4224 + l / 2]?.getD 0#32).toNat ≤ jlvl.toNat ∧
    ∃ j < te, (scra[4224 + 5 * mv + j]?.getD 0#32).toNat = l ^^^ 1) ∧
  (∀ r < nres.toNat, (scra[4224 + 43 * mv + r]?.getD 0#32).toNat < nc) ∧
  (∀ β : Nat → Bool,
    (∀ r < nres.toNat, dk6Sat β scra (scra[4224 + 43 * mv + r]?.getD 0#32).toNat) →
    ∃ k < nkl.toNat, evalLitVal β (scra[4224 + 8 * mv + k]?.getD 0#32).toNat = true)

/-- Helper predicate expressing the precondition of `DefK6AnaPost`. -/
@[expose] public def AnaPre (scr0 : List (BitVec 32)) (confl_cid : BitVec 32) : Prop :=
  let mv := (scr0[fkhMaxV]?.getD 0#32).toNat
  let nc := (scr0[fkhNc]?.getD 0#32).toNat
  let te := (scr0[fkhTrlEnd]?.getD 0#32).toNat
  DefK6Inv scr0 ∧ 0 < (scr0[fkhLvl]?.getD 0#32).toNat ∧ confl_cid.toNat < nc ∧
  ∀ k < dk6Sz scr0 confl_cid.toNat,
    ∃ j < te, (scr0[4224 + 5 * mv + j]?.getD 0#32).toNat = dk6Lit scr0 confl_cid.toNat k ^^^ 1

public theorem fidAnaInv_refl (scr0 : List (BitVec 32)) (mv : Nat) :
    FidAnaInv scr0 mv scr0 :=
  ⟨rfl, fun _ _ => rfl, rfl, fun _ _ _ => rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem fidAnaInv_to_post {scr0 scra : List (BitVec 32)} {mv : Nat}
    (hnc : (scr0[4193]?.getD 0#32).toNat ≤ 4 * mv)
    (hk : FidAnaInv scr0 mv scra) : FidAnaPost scr0 mv scra :=
  ⟨hk.1, fun i hi => hk.2.1 i (n_lt_d hi rfl), hk.2.1 4194 (d_true rfl),
    by rw [hk.2.1 4193 (d_true rfl)]; exact Nat.le_refl _,
    fun cid hcid => hk.2.2.2.2.2.2 _ (k_reg_ge_base 29 37 rfl)
      (k_reg_lt_base 37 4 43 (Nat.lt_of_lt_of_le hcid hnc) rfl),
    hk.2.2.1, hk.2.2.2.1 4205 (d_true rfl) (d_true rfl), hk.2.2.2.1 4207 (d_true rfl) (d_true rfl),
    hk.2.2.2.2.2.1 4213 (d_true rfl) (d_true rfl), hk.2.2.2.2.2.1 4214 (d_true rfl) (d_true rfl),
    hk.2.2.2.2.2.1 4215 (d_true rfl) (d_true rfl), hk.2.2.2.2.2.1 4216 (d_true rfl) (d_true rfl)⟩

public theorem fidAnaInv_eq_set {scr0 scra scr' : List (BitVec 32)} {mv idx : Nat}
    {v : BitVec 32} (heq : scr' = scra.set idx v)
    (hidx : idx = 4204 ∨ (4208 ≤ idx ∧ idx < 4211) ∨ idx = 4212 ∨
      (4224 + 6 * mv ≤ idx ∧ idx < 4224 + 9 * mv) ∨ 4224 + 47 * mv ≤ idx)
    (hk : FidAnaInv scr0 mv scra) :
    FidAnaInv scr0 mv scr' := by
  have hne_hdr : ∀ i, i < 4224 → i ≠ 4204 → (i < 4208 ∨ 4211 ≤ i) → i ≠ 4212 → idx ≠ i := by
    intro i hi h4 h8 h12
    rcases hidx with rfl | ⟨hlo, hhi⟩ | rfl | ⟨hlo, _⟩ | hlo
    · exact h4.symm
    · rcases h8 with hlt | hge
      · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hlo)
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hhi hge)
    · exact h12.symm
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_add_right _ _) hlo))
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.le_add_right _ _) hlo))
  have hne_cl : ∀ i, 4224 + 29 * mv ≤ i → i < 4224 + 43 * mv → idx ≠ i := by
    intro i h1 h2; have h4 := Nat.le_trans (Nat.le_add_right _ _) h1
    rcases hidx with rfl | ⟨_, hhi⟩ | rfl | ⟨_, hhi⟩ | hlo
    · exact (n_ne_gt_d h4 rfl).symm
    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (n_lt_d hhi rfl) h4)
    · exact (n_ne_gt_d h4 rfl).symm
    · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hhi (Nat.le_trans (k_base_le_base 9 29 rfl) h1))
    · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le h2 (Nat.le_trans (k_base_le_base 43 47 rfl) hlo))
  refine heq ▸ ⟨by rw [List.length_set, hk.1],
    fun i hi => by rw [List.getElem?_set_ne (hne_hdr i (n_lt_d hi rfl) (n_ne_lt_d hi rfl)
      (Or.inl (n_lt_d hi rfl)) (n_ne_lt_d hi rfl))]; exact hk.2.1 i hi,
    by rw [List.getElem?_set_ne (hne_hdr 4199 (d_true rfl) (d_true rfl) (Or.inl (d_true rfl))
      (d_true rfl))]; exact hk.2.2.1,
    fun i h1 h2 => by rw [List.getElem?_set_ne (hne_hdr i (n_lt_d h2 rfl) (n_ne_gt_d h1 rfl)
      (Or.inl h2) (n_ne_lt_d h2 rfl))]; exact hk.2.2.2.1 i h1 h2,
    by rw [List.getElem?_set_ne (hne_hdr 4211 (d_true rfl) (d_true rfl) (Or.inr (Nat.le_refl _))
      (d_true rfl))]; exact hk.2.2.2.2.1,
    fun i h1 h2 => by rw [List.getElem?_set_ne (hne_hdr i h2 (n_ne_gt_d h1 rfl)
      (Or.inr (Nat.le_trans (d_true rfl) h1)) (n_ne_gt_d h1 rfl))]; exact hk.2.2.2.2.2.1 i h1 h2,
    fun i h1 h2 => by rw [List.getElem?_set_ne (hne_cl i h1 h2)]; exact hk.2.2.2.2.2.2 i h1 h2⟩

public theorem fidAnaInv_bufOk {scr0 scra : List (BitVec 32)} {mv : BitVec 32}
    (hok : FidK6BufOk scr0) (_h4214 : 4214 < scr0.length) (hmv_eq : scr0[4214]?.getD 0#32 = mv)
    (_hmv_hi : mv.toNat ≤ 8192) (hk : FidAnaInv scr0 mv.toNat scra) :
    FidK6BufOk scra := by
  refine fidK6BufOk_of_pres hok hk.1 ?_ (hk.2.1 4193 (d_true rfl))
    (hk.2.2.2.1 4206 (d_true rfl) (d_true rfl)) (hk.2.2.2.1 4207 (d_true rfl) (d_true rfl)) ?_
  · unfold fkhMaxV; exact hk.2.2.2.2.2.1 4214 (d_true rfl) (d_true rfl)
  · intro cid hcid
    have hnc_le := fidK6BufOk_nc_le hok; unfold fkhNc fkhMaxV at hnc_le; rw [hmv_eq] at hnc_le
    unfold fkhNc at hcid; unfold fkhMaxV; rw [hmv_eq]
    have h4 := Nat.lt_of_lt_of_le hcid hnc_le
    have h29 := hk.2.2.2.2.2.2 _ (k_reg_ge_base 29 29 rfl) (k_reg_lt_base 29 4 43 h4 rfl)
    have h33 := hk.2.2.2.2.2.2 _ (k_reg_ge_base 29 33 rfl) (k_reg_lt_base 33 4 43 h4 rfl)
    have h37 := hk.2.2.2.2.2.2 _ (k_reg_ge_base 29 37 rfl) (k_reg_lt_base 37 4 43 h4 rfl)
    exact ⟨h29, by rw [h33], by rw [h33], h37⟩

public theorem fidAnaInv_to_post_ok {scr0 scra : List (BitVec 32)} {mv : BitVec 32}
    (hok : FidK6BufOk scr0) (h4214 : 4214 < scr0.length) (hmv : scr0[4214]?.getD 0#32 = mv)
    (hmv_hi : mv.toNat ≤ 8192) (hk : FidAnaInv scr0 mv.toNat scra) :
    FidAnaPost scr0 mv.toNat scra ∧ FidK6BufOk scra := by
  have hnc : (scr0[4193]?.getD 0#32).toNat ≤ 4 * mv.toNat := by
    have := fidK6BufOk_nc_le hok; unfold fkhNc fkhMaxV at this; rwa [hmv] at this
  exact ⟨fidAnaInv_to_post hnc hk, fidAnaInv_bufOk hok h4214 hmv hmv_hi hk⟩

public theorem fidAnaInv_of_ana_cl {scr0 scra scrb : List (BitVec 32)} {mv : Nat}
    (hk : FidAnaInv scr0 mv scra) (h4214 : 4214 < scr0.length)
    (hmv_eq : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv) (_hmv_hi : mv ≤ 8192)
    (hlb : scrb.length = scra.length)
    (ha : ∀ idx < scra.length, idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
      (idx < 4224 + 6 * (scra[fkhMaxV]?.getD 0#32).toNat ∨
        4224 + 9 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) →
      (idx < 4224 + 43 * (scra[fkhMaxV]?.getD 0#32).toNat ∨
        4224 + 45 * (scra[fkhMaxV]?.getD 0#32).toNat ≤ idx) →
      scrb[idx]? = scra[idx]?) :
    FidAnaInv scr0 mv scrb := by
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv := by
    unfold fkhMaxV; rw [hk.2.2.2.2.2.1 4214 (d_true rfl) (d_true rfl), hmv_eq,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt _hmv_hi (d_true rfl))]
  rw [hmva] at ha; unfold fkhNana fkhNkl fkhNres fkhOpen at ha
  have hhdr : ∀ i, i < 4224 → i ≠ 4208 → i ≠ 4209 → i ≠ 4210 → i ≠ 4212 →
      scrb[i]? = scra[i]? := fun i hi h1 h2 h3 h4 => by
    by_cases hlt : i < scra.length
    · exact ha i hlt h1 h2 h3 h4 (Or.inl (k_hdr_lt_kbase hi)) (Or.inl (k_hdr_lt_kbase hi))
    · rw [List.getElem?_eq_none (hlb ▸ Nat.le_of_not_lt hlt),
        List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
  have _ := h4214
  refine ⟨hlb.trans hk.1,
    fun i hi => by rw [hhdr i (n_lt_d hi rfl) (n_ne_lt_d hi rfl) (n_ne_lt_d hi rfl)
      (n_ne_lt_d hi rfl) (n_ne_lt_d hi rfl)]; exact hk.2.1 i hi,
    by rw [hhdr 4199 (d_true rfl) (d_true rfl) (d_true rfl) (d_true rfl) (d_true rfl)]
       exact hk.2.2.1,
    fun i h1 h2 => by rw [hhdr i (n_lt_d h2 rfl) (Nat.ne_of_lt h2) (n_ne_lt_d h2 rfl)
      (n_ne_lt_d h2 rfl) (n_ne_lt_d h2 rfl)]; exact hk.2.2.2.1 i h1 h2,
    by rw [hhdr 4211 (d_true rfl) (d_true rfl) (d_true rfl) (d_true rfl) (d_true rfl)]
       exact hk.2.2.2.2.1,
    fun i h1 h2 => by rw [hhdr i h2 (n_ne_gt_d h1 rfl) (n_ne_gt_d h1 rfl) (n_ne_gt_d h1 rfl)
      (n_ne_gt_d h1 rfl)]; exact hk.2.2.2.2.2.1 i h1 h2,
    fun i h1 h2 => by
      by_cases hi : i < scra.length
      · have h4 := Nat.le_trans (Nat.le_add_right _ _) h1
        rw [ha i hi (n_ne_gt_d h4 rfl) (n_ne_gt_d h4 rfl) (n_ne_gt_d h4 rfl) (n_ne_gt_d h4 rfl)
          (Or.inr (Nat.le_trans (k_base_le_base 9 29 rfl) h1)) (Or.inl h2)]
        exact hk.2.2.2.2.2.2 i h1 h2
      · rw [List.getElem?_eq_none (hlb ▸ Nat.le_of_not_lt hi), ← hk.2.2.2.2.2.2 i h1 h2,
          List.getElem?_eq_none (Nat.le_of_not_lt hi)]⟩

private theorem fidAnaPost_of_pres_cl {scr0 scra scrb : List (BitVec 32)} {mv : Nat}
    (hp : FidAnaPost scr0 mv scra) (hok : FidK6BufOk scra)
    (hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv) (hlb : scrb.length = scra.length)
    (hlo : ∀ i < 4195, scrb[i]? = scra[i]?) (h4199 : scrb[4199]? = scra[4199]?)
    (h4205 : ∀ i, 4205 ≤ i → i ≤ 4207 → scrb[i]? = scra[i]?)
    (h4213 : ∀ i, 4213 ≤ i → i ≤ 4216 → scrb[i]? = scra[i]?)
    (hcl : ∀ k, (k = 29 ∨ k = 33 ∨ k = 37) → ∀ cid < 4 * mv,
      scrb[4224 + k * mv + cid]? = scra[4224 + k * mv + cid]?) :
    FidAnaPost scr0 mv scrb ∧ FidK6BufOk scrb := by
  have hnc_le : (scra[fkhNc]?.getD 0#32).toNat ≤ 4 * mv := by
    have := fidK6BufOk_nc_le hok; rwa [hmva] at this
  refine ⟨⟨hlb.trans hp.1,
      fun i hi => by rw [hlo i (n_lt_d hi rfl)]; exact hp.2.1 i hi,
      by rw [hlo 4194 (d_true rfl)]; exact hp.2.2.1,
      by rw [hlo 4193 (d_true rfl)]; exact hp.2.2.2.1,
      fun cid hcid => by
        rw [hcl 37 (Or.inr (Or.inr rfl)) cid
          (Nat.lt_of_lt_of_le hcid (Nat.le_trans hp.2.2.2.1 hnc_le))]
        exact hp.2.2.2.2.1 cid hcid,
      by rw [h4199]; exact hp.2.2.2.2.2.1,
      by rw [h4205 4205 (d_true rfl) (d_true rfl)]; exact hp.2.2.2.2.2.2.1,
      by rw [h4205 4207 (d_true rfl) (d_true rfl)]; exact hp.2.2.2.2.2.2.2.1,
      by rw [h4213 4213 (d_true rfl) (d_true rfl)]; exact hp.2.2.2.2.2.2.2.2.1,
      by rw [h4213 4214 (d_true rfl) (d_true rfl)]; exact hp.2.2.2.2.2.2.2.2.2.1,
      by rw [h4213 4215 (d_true rfl) (d_true rfl)]; exact hp.2.2.2.2.2.2.2.2.2.2.1,
      by rw [h4213 4216 (d_true rfl) (d_true rfl)]; exact hp.2.2.2.2.2.2.2.2.2.2.2⟩,
    fidK6BufOk_of_pres hok hlb (by unfold fkhMaxV; exact h4213 4214 (d_true rfl) (d_true rfl))
      (hlo 4193 (d_true rfl)) (h4205 4206 (d_true rfl) (d_true rfl))
      (h4205 4207 (d_true rfl) (d_true rfl)) (fun cid hcid => by
        rw [hmva]; have h4 := Nat.lt_of_lt_of_le hcid hnc_le
        have h33 := hcl 33 (Or.inr (Or.inl rfl)) cid h4
        exact ⟨hcl 29 (Or.inl rfl) cid h4, by rw [h33], by rw [h33],
          hcl 37 (Or.inr (Or.inr rfl)) cid h4⟩)⟩

private theorem fidAnaPost_of_unit_push {scr0 scra : List (BitVec 32)} {mv nc nu1 : BitVec 32}
    {nu : Nat} (hp : FidAnaPost scr0 mv.toNat scra) (hok : FidK6BufOk scra)
    (hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv.toNat) :
    let scrb := (scra.set (4224 + 41 * mv.toNat + nu) nc).set 4211 nu1
    FidAnaPost scr0 mv.toNat scrb ∧ FidK6BufOk scrb := by
  intro scrb
  have hne : ∀ idx, idx ≠ 4211 → idx ≠ 4224 + 41 * mv.toNat + nu → scrb[idx]? = scra[idx]? := by
    intro idx h1 h2; dsimp only [scrb]
    rw [List.getElem?_set_ne h1.symm, List.getElem?_set_ne h2.symm]
  have hlb : scrb.length = scra.length := by
    dsimp only [scrb]; rw [List.length_set, List.length_set]
  refine fidAnaPost_of_pres_cl hp hok hmva hlb
    (fun i hi => hne i (n_ne_lt_d hi rfl) (k_hdr_ne_reg (n_lt_d hi rfl)))
    (hne 4199 (d_true rfl) (k_hdr_ne_reg (d_true rfl)))
    (fun i _ h2 => hne i (Nat.ne_of_lt (Nat.lt_of_le_of_lt h2 (d_true rfl)))
      (k_hdr_ne_reg (Nat.lt_of_le_of_lt h2 (d_true rfl))))
    (fun i h1 h2 => hne i (n_ne_gt_d h1 rfl) (k_hdr_ne_reg (Nat.lt_of_le_of_lt h2 (d_true rfl))))
    (fun k hk cid hcid => ?_)
  rcases hk with rfl | rfl | rfl
  · exact hne _ (k_hdr_ne_add rfl) (k_reg_ne_lo 29 4 41 hcid rfl)
  · exact hne _ (k_hdr_ne_add rfl) (k_reg_ne_lo 33 4 41 hcid rfl)
  · exact hne _ (k_hdr_ne_add rfl) (k_reg_ne_lo 37 4 41 hcid rfl)

/-! ## 3. Semantic Commit, Unit-Push, Watch, Backtrack & Assign Lemmas -/

private theorem dk6_cl_orig_of_eq {s s' : List (BitVec 32)}
    (hmv : s'[fkhMaxV]? = s[fkhMaxV]?) (honc : s'[fkhOrigNc]? = s[fkhOrigNc]?)
    (hcl_ok : DefK6ClausesOk s)
    (hcl : ∀ c < (s[fkhNc]?.getD 0#32).toNat,
      s'[4224 + 29 * (s[fkhMaxV]?.getD 0#32).toNat + c]? =
        s[4224 + 29 * (s[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      s'[4224 + 33 * (s[fkhMaxV]?.getD 0#32).toNat + c]? =
        s[4224 + 33 * (s[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      s'[4224 + 37 * (s[fkhMaxV]?.getD 0#32).toNat + c]? =
        s[4224 + 37 * (s[fkhMaxV]?.getD 0#32).toNat + c]?)
    (har : ∀ k < (s[fkhAlen]?.getD 0#32).toNat,
      s'[4224 + 47 * (s[fkhMaxV]?.getD 0#32).toNat + k]? =
        s[4224 + 47 * (s[fkhMaxV]?.getD 0#32).toNat + k]?) :
    (∀ c < (s[fkhNc]?.getD 0#32).toNat, dk6Sz s' c = dk6Sz s c) ∧
    (∀ c < (s[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz s c, dk6Lit s' c k = dk6Lit s c k) ∧
    DefK6OrigPres s s' := by
  have hsz : ∀ c < (s[fkhNc]?.getD 0#32).toNat, dk6Sz s' c = dk6Sz s c := fun c hc => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv, (hcl c hc).2.1]
  have hlit : ∀ c < (s[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz s c, dk6Lit s' c k = dk6Lit s c k :=
    fun c hc k hk => by
      dsimp only [dk6Lit]; rw [hmv]
      have hof : dk6Off s' c = dk6Off s c := by dsimp only [dk6Off]; rw [hmv, (hcl c hc).1]
      rw [hof, Nat.add_assoc, har _ (dk6_off_add_lt_of_end (hcl_ok.2.2.1 c hc).1 hk)]
  exact ⟨hsz, hlit, honc, hmv, fun c hc =>
    have hc_nc := Nat.lt_of_lt_of_le hc hcl_ok.2.1
    ⟨by dsimp only [dk6Aux]; rw [hmv, (hcl c hc_nc).2.2], hsz c hc_nc,
      fun k hk => ⟨k, hsz c hc_nc ▸ hk, hlit c hc_nc k hk⟩⟩⟩

private theorem ana_commit_sets {scrb : List (BitVec 32)} {mv nc alen acap nkl nres : BitVec 32}
    (hfit : 4224 + 47 * mv.toNat + acap.toNat ≤ scrb.length) (hlen_lt : scrb.length < 2 ^ 30)
    (hmv_hi : mv.toNat ≤ 8192) (hnc_lt : nc.toNat < 4 * mv.toNat)
    (hnkl_hi : nkl.toNat ≤ mv.toNat) (halen_le : alen.toNat + nkl.toNat + nres.toNat ≤ acap.toNat) :
    let scrc := ((((scrb.set 4206 ((alen + nkl) + nres)).set
      (4224 + 29 * mv.toNat + nc.toNat) alen).set
      (4224 + 33 * mv.toNat + nc.toNat) (nkl ||| 1073741824#32)).set
      (4224 + 37 * mv.toNat + nc.toNat) nres).set 4193 (nc + 1#32)
    scrc.length = scrb.length ∧ (nc + 1#32).toNat = nc.toNat + 1 ∧
    ((alen + nkl) + nres).toNat = alen.toNat + nkl.toNat + nres.toNat ∧
    ((nkl ||| 1073741824#32) &&& 65535#32) = nkl ∧
    scrc[4193]? = some (nc + 1#32) ∧ scrc[4206]? = some ((alen + nkl) + nres) ∧
    scrc[4224 + 29 * mv.toNat + nc.toNat]? = some alen ∧
    scrc[4224 + 33 * mv.toNat + nc.toNat]? = some (nkl ||| 1073741824#32) ∧
    scrc[4224 + 37 * mv.toNat + nc.toNat]? = some nres ∧
    (∀ c < nc.toNat,
      scrc[4224 + 29 * mv.toNat + c]? = scrb[4224 + 29 * mv.toNat + c]? ∧
      scrc[4224 + 33 * mv.toNat + c]? = scrb[4224 + 33 * mv.toNat + c]? ∧
      scrc[4224 + 37 * mv.toNat + c]? = scrb[4224 + 37 * mv.toNat + c]?) ∧
    (∀ idx < 4224 + 29 * mv.toNat, idx ≠ 4206 → idx ≠ 4193 → scrc[idx]? = scrb[idx]?) ∧
    (∀ idx, 4224 + 41 * mv.toNat ≤ idx → scrc[idx]? = scrb[idx]?) := by
  intro scrc
  have htot_u32 : alen.toNat + nkl.toNat + nres.toNat < 2 ^ 32 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans halen_le
      (Nat.le_trans (Nat.le_add_left _ _) hfit)) hlen_lt) (d_true rfl)
  have hal1 : (alen + nkl).toNat = alen.toNat + nkl.toNat :=
    scr_bv32_add (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) htot_u32)
  have hpres : ∀ idx, idx ≠ 4206 → idx ≠ 4193 →
      idx ≠ 4224 + 29 * mv.toNat + nc.toNat → idx ≠ 4224 + 33 * mv.toNat + nc.toNat →
      idx ≠ 4224 + 37 * mv.toNat + nc.toNat → scrc[idx]? = scrb[idx]? := by
    intro idx ha hb hc hd he; dsimp only [scrc]
    rw [List.getElem?_set_ne hb.symm, List.getElem?_set_ne he.symm,
      List.getElem?_set_ne hd.symm, List.getElem?_set_ne hc.symm, List.getElem?_set_ne ha.symm]
  refine ⟨by dsimp only [scrc]; repeat rw [List.length_set],
    scr_bv32_add1 (n_succ_lt_u32 4 hnc_lt hmv_hi rfl),
    by rw [scr_bv32_add (by rw [hal1]; exact htot_u32), hal1],
    by apply BitVec.eq_of_toNat_eq
       rw [BitVec.toNat_and, BitVec.toNat_or,
         show (1073741824#32 : BitVec 32).toNat = 2 ^ 30 from rfl,
         show (65535#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
         Nat.or_mod_two_pow, show 2 ^ 30 % 2 ^ 16 = 0 from rfl, Nat.or_zero]
       exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hnkl_hi hmv_hi) (d_true rfl)),
    by dsimp only [scrc]; apply List.getElem?_set_self; repeat rw [List.length_set]
       exact k_hdr_lt hfit rfl,
    by dsimp only [scrc]
       rw [List.getElem?_set_ne (d_true rfl), List.getElem?_set_ne (k_hdr_ne_add rfl),
         List.getElem?_set_ne (k_hdr_ne_add rfl), List.getElem?_set_ne (k_hdr_ne_add rfl)]
       exact List.getElem?_set_self (k_hdr_lt hfit rfl),
    by dsimp only [scrc]
       rw [List.getElem?_set_ne (k_hdr_ne_reg (d_true rfl)),
         List.getElem?_set_ne (k_reg_ne_hi 29 4 37 hnc_lt rfl),
         List.getElem?_set_ne (k_reg_ne_hi 29 4 33 hnc_lt rfl)]
       apply List.getElem?_set_self; rw [List.length_set]; exact k_reg_lt_len 29 4 hnc_lt hfit rfl,
    by dsimp only [scrc]
       rw [List.getElem?_set_ne (k_hdr_ne_reg (d_true rfl)),
         List.getElem?_set_ne (k_reg_ne_hi 33 4 37 hnc_lt rfl)]
       apply List.getElem?_set_self; repeat rw [List.length_set]
       exact k_reg_lt_len 33 4 hnc_lt hfit rfl,
    by dsimp only [scrc]; rw [List.getElem?_set_ne (k_hdr_ne_reg (d_true rfl))]
       apply List.getElem?_set_self; repeat rw [List.length_set]
       exact k_reg_lt_len 37 4 hnc_lt hfit rfl,
    fun c hc => have hc4 := Nat.lt_trans hc hnc_lt
      ⟨hpres _ (k_hdr_ne_add rfl) (k_hdr_ne_add rfl) (k_reg_same_ne (Nat.ne_of_lt hc))
        (k_reg_ne_lo 29 4 33 hc4 rfl) (k_reg_ne_lo 29 4 37 hc4 rfl),
       hpres _ (k_hdr_ne_add rfl) (k_hdr_ne_add rfl) (k_reg_ne_hi 29 4 33 hnc_lt rfl)
        (k_reg_same_ne (Nat.ne_of_lt hc)) (k_reg_ne_lo 33 4 37 hc4 rfl),
       hpres _ (k_hdr_ne_add rfl) (k_hdr_ne_add rfl) (k_reg_ne_hi 29 4 37 hnc_lt rfl)
        (k_reg_ne_hi 33 4 37 hnc_lt rfl) (k_reg_same_ne (Nat.ne_of_lt hc))⟩,
    fun idx hlt h1 h2 => hpres idx h1 h2
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt (k_reg_ge_base 29 29 rfl)))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt (k_reg_ge_base 29 33 rfl)))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt (k_reg_ge_base 29 37 rfl))),
    fun idx hge => have h4 := Nat.le_trans (Nat.le_add_right _ _) hge
      hpres idx (n_ne_gt_d h4 rfl) (n_ne_gt_d h4 rfl)
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base 29 4 41 hnc_lt rfl) hge))
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base 33 4 41 hnc_lt rfl) hge))
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (k_reg_lt_base 37 4 41 hnc_lt rfl) hge))⟩

private theorem fidAnaCommit_fin {scr0 scrb : List (BitVec 32)}
    {mv nc alen acap nkl nres : BitVec 32}
    (hok : FidK6BufOk scr0) (hk : FidAnaInv scr0 mv.toNat scrb) (h4214 : 4214 < scr0.length)
    (hmv_eq : scr0[4214]?.getD 0#32 = mv) (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (hnc_eq : scr0[4193]? = some nc) (hac_eq : scr0[4207]? = some acap)
    (hnc_lt : nc.toNat < 4 * mv.toNat) (hnkl_hi : nkl.toNat ≤ mv.toNat)
    (halen_le : alen.toNat + nkl.toNat + nres.toNat ≤ acap.toNat) :
    let scrc := ((((scrb.set 4206 ((alen + nkl) + nres)).set
      (4224 + 29 * mv.toNat + nc.toNat) alen).set
      (4224 + 33 * mv.toNat + nc.toNat) (nkl ||| 1073741824#32)).set
      (4224 + 37 * mv.toNat + nc.toNat) nres).set 4193 (nc + 1#32)
    FidAnaPost scr0 mv.toNat scrc ∧ FidK6BufOk scrc := by
  intro scrc
  have hfit := fidK6BufOk_fit hok; unfold fkhMaxV fkhAcap at hfit
  rw [hmv_eq, hac_eq, Option.getD_some] at hfit
  have hlen_lt := fidK6BufOk_len_lt hok
  obtain ⟨hlc_b, hnc1, hal_sum, hcm_sz, h4193c, h4206c, hofc, hmtc, haxc, hcl_old, hlo, _⟩ :=
    ana_commit_sets (hk.1.symm ▸ hfit) (hk.1.symm ▸ hlen_lt) hmv_hi hnc_lt hnkl_hi halen_le
  have hlc : scrc.length = scr0.length := hlc_b.trans hk.1
  have hhdr : ∀ i, decide (i < 4224 ∧ i ≠ 4206 ∧ i ≠ 4193) = true → scrc[i]? = scrb[i]? :=
    fun i h => hlo i (k_hdr_lt_kbase (d_true h).1) (d_true h).2.1 (d_true h).2.2
  have h4207c : scrc[4207]? = some acap := by
    rw [hhdr 4207 rfl, hk.2.2.2.1 4207 (d_true rfl) (d_true rfl), hac_eq]
  have h4214c : scrc[4214]? = some mv := by
    rw [hhdr 4214 rfl, hk.2.2.2.2.2.1 4214 (d_true rfl) (d_true rfl), ← hmv_eq,
      List.getElem?_eq_getElem h4214, Option.getD_some]
  refine ⟨⟨hlc,
      fun i hi => by
        rw [hlo i (k_hdr_lt_kbase (n_lt_d hi rfl)) (n_ne_lt_d hi rfl) (Nat.ne_of_lt hi)]
        exact hk.2.1 i (n_lt_d hi rfl),
      by rw [hhdr 4194 rfl]; exact hk.2.1 4194 (d_true rfl),
      by rw [hnc_eq, h4193c, Option.getD_some, Option.getD_some, hnc1]; exact Nat.le_succ _,
      fun cid hcid => by
        rw [hnc_eq, Option.getD_some] at hcid; rw [(hcl_old cid hcid).2.2]
        exact hk.2.2.2.2.2.2 _ (k_reg_ge_base 29 37 rfl)
          (k_reg_lt_base 37 4 43 (Nat.lt_trans hcid hnc_lt) rfl),
      by rw [hhdr 4199 rfl]; exact hk.2.2.1,
      by rw [hhdr 4205 rfl]; exact hk.2.2.2.1 4205 (d_true rfl) (d_true rfl),
      by rw [h4207c, hac_eq],
      by rw [hhdr 4213 rfl]; exact hk.2.2.2.2.2.1 4213 (d_true rfl) (d_true rfl),
      by rw [h4214c, List.getElem?_eq_getElem h4214, ← hmv_eq, List.getElem?_eq_getElem h4214,
           Option.getD_some],
      by rw [hhdr 4215 rfl]; exact hk.2.2.2.2.2.1 4215 (d_true rfl) (d_true rfl),
      by rw [hhdr 4216 rfl]; exact hk.2.2.2.2.2.1 4216 (d_true rfl) (d_true rfl)⟩,
    ⟨by unfold fkhMaxV; rw [h4214c, Option.getD_some]; exact hmv_lo,
     by unfold fkhMaxV; rw [h4214c, Option.getD_some]; exact hmv_hi,
     by unfold fkhMaxV fkhAcap; rw [h4214c, h4207c, Option.getD_some, Option.getD_some, hlc]
        exact hfit,
     hlc.symm ▸ hlen_lt,
     by unfold fkhNc fkhMaxV; rw [h4193c, h4214c, Option.getD_some, Option.getD_some, hnc1]
        exact Nat.succ_le_of_lt hnc_lt,
     by unfold fkhAlen fkhAcap; rw [h4206c, h4207c, Option.getD_some, Option.getD_some, hal_sum]
        exact halen_le,
     fun cid hcid => by
      unfold fkhNc at hcid; rw [h4193c, Option.getD_some, hnc1] at hcid
      unfold fkhMaxV fkhAcap; rw [h4214c, h4207c, Option.getD_some, Option.getD_some]
      by_cases hlt : cid < nc.toNat
      · have h0 := hok.2.2.2.2.2.2 cid (by unfold fkhNc; rw [hnc_eq, Option.getD_some]; exact hlt)
        unfold fkhMaxV fkhAcap at h0; rw [hmv_eq, hac_eq, Option.getD_some] at h0
        have hc4 := Nat.lt_trans hlt hnc_lt; obtain ⟨h29, h33, h37⟩ := hcl_old cid hlt
        rw [h29, h33, h37,
          hk.2.2.2.2.2.2 _ (k_reg_ge_base 29 29 rfl) (k_reg_lt_base 29 4 43 hc4 rfl),
          hk.2.2.2.2.2.2 _ (k_reg_ge_base 29 33 rfl) (k_reg_lt_base 33 4 43 hc4 rfl),
          hk.2.2.2.2.2.2 _ (k_reg_ge_base 29 37 rfl) (k_reg_lt_base 37 4 43 hc4 rfl)]
        exact h0
      · have hcid_eq : cid = nc.toNat := n_eq_of_lt_succ hcid hlt; subst hcid_eq
        rw [hofc, hmtc, haxc, Option.getD_some, Option.getD_some, Option.getD_some]
        dsimp only; rw [hcm_sz]
        exact ⟨Nat.le_trans (Nat.le_add_right _ _) halen_le, fun _ => halen_le⟩⟩⟩

/-- Semantic preservation across committing the new learned clause `nc` in `fidAnaCommitExpr`. -/
private theorem dk6_inv_of_ana_commit {scr0 scra scrb : List (BitVec 32)}
    {mv nc alen acap uip jlvl nkl nres : BitVec 32}
    (hmv_a : scra[fkhMaxV]?.getD 0#32 = mv) (hnc_a : scra[fkhNc]?.getD 0#32 = nc)
    (hal_a : scra[fkhAlen]?.getD 0#32 = alen) (hac_a : scra[fkhAcap]?.getD 0#32 = acap)
    (hmv_hi : mv.toNat ≤ 8192) (hnc_lt : nc.toNat < 4 * mv.toNat)
    (hnkl_hi : nkl.toNat ≤ mv.toNat)
    (halen_le : alen.toNat + nkl.toNat + nres.toNat ≤ acap.toNat)
    (hready : AnaReadySem scr0 scra uip jlvl nkl nres)
    (hlb : scrb.length = scra.length)
    (hpre_b : ∀ idx < 4224 + 47 * mv.toNat + alen.toNat, scrb[idx]? = scra[idx]?)
    (hkl_cp : ∀ k < nkl.toNat,
      scrb[4224 + 47 * mv.toNat + alen.toNat + k]? = scra[4224 + 8 * mv.toNat + k]?)
    (hres_cp : ∀ r < nres.toNat,
      scrb[4224 + 47 * mv.toNat + alen.toNat + nkl.toNat + r]? = scra[4224 + 43 * mv.toNat + r]?) :
    let scrc := ((((scrb.set 4206 ((alen + nkl) + nres)).set
      (4224 + 29 * mv.toNat + nc.toNat) alen).set
      (4224 + 33 * mv.toNat + nc.toNat) (nkl ||| 1073741824#32)).set
      (4224 + 37 * mv.toNat + nc.toNat) nres).set 4193 (nc + 1#32)
    DefK6ClausesOk scrc ∧ DefK6UnitsOk scrc ∧
    (∃ chains, DefK6WatchesOkWith scrc chains ∧
      2 * nc.toNat ∉ chains.flatten ∧ 2 * nc.toNat + 1 ∉ chains.flatten) ∧
    DefK6TrailOk scrc ∧ DefK6FlagsClean scrc ∧ DefK6OrigPres scr0 scrc ∧
    dk6Sz scrc nc.toNat = nkl.toNat ∧
    (∀ k < nkl.toNat, dk6Lit scrc nc.toNat k = (scra[4224 + 8 * mv.toNat + k]?.getD 0#32).toNat) ∧
    (∀ idx < 4224 + 29 * mv.toNat, idx ≠ fkhNc → idx ≠ fkhAlen → scrc[idx]? = scra[idx]?) := by
  intro scrc
  rcases hready with ⟨hinva, horiga, _, _, _, _, _, hkl_lt, _, hres_lt, hent⟩
  have hfit := fidK6BufOk_fit hinva.1; rw [hmv_a, hac_a] at hfit
  have hlen_lt := fidK6BufOk_len_lt hinva.1
  obtain ⟨_, hnc1, hal_sum, hcm_sz_bv, hnc_c, hal_c, hof_nc, hmt_nc, hax_nc, hcl_b, hlo_b, hhi_b⟩ :=
    ana_commit_sets (hlb.symm ▸ hfit) (hlb.symm ▸ hlen_lt) hmv_hi hnc_lt hnkl_hi halen_le
  have hlo : ∀ idx < 4224 + 29 * mv.toNat, idx ≠ 4206 → idx ≠ 4193 → scrc[idx]? = scra[idx]? :=
    fun idx hlt h1 h2 => (hlo_b idx hlt h1 h2).trans
      (hpre_b idx (Nat.lt_of_lt_of_le hlt (k_reg_ge_base 29 47 rfl)))
  have hhdr : ∀ i, decide (i < 4224 ∧ i ≠ 4206 ∧ i ≠ 4193) = true → scrc[i]? = scra[i]? :=
    fun i h => hlo i (k_hdr_lt_kbase (d_true h).1) (d_true h).2.1 (d_true h).2.2
  have hlo_reg : ∀ (k c : Nat) {x : Nat}, x < c * mv.toNat → decide (k + c ≤ 29) = true →
      scrc[4224 + k * mv.toNat + x]? = scra[4224 + k * mv.toNat + x]? := fun k c {_} hx hk =>
    hlo _ (k_reg_lt_base k c 29 hx hk) (k_hdr_ne_add rfl) (k_hdr_ne_add rfl)
  have hhi_reg : ∀ (k c : Nat) {x : Nat}, x < c * mv.toNat → decide (41 ≤ k) = true →
      decide (k + c ≤ 47) = true →
      scrc[4224 + k * mv.toNat + x]? = scra[4224 + k * mv.toNat + x]? := fun k c {_} hx h1 h2 =>
    (hhi_b _ (k_reg_ge_base 41 k h1)).trans (hpre_b _ (k_reg_lt_reg k c 47 hx h2))
  have hmv_c : scrc[fkhMaxV]? = scra[fkhMaxV]? := hhdr fkhMaxV rfl
  have hnv_c : scrc[fkhNv]? = scra[fkhNv]? := hhdr fkhNv rfl
  have honc_c : scrc[fkhOrigNc]? = scra[fkhOrigNc]? := hhdr fkhOrigNc rfl
  have hcl_old : ∀ c < nc.toNat,
      scrc[4224 + 29 * mv.toNat + c]? = scra[4224 + 29 * mv.toNat + c]? ∧
      scrc[4224 + 33 * mv.toNat + c]? = scra[4224 + 33 * mv.toNat + c]? ∧
      scrc[4224 + 37 * mv.toNat + c]? = scra[4224 + 37 * mv.toNat + c]? := fun c hc =>
    have hc4 := Nat.lt_trans hc hnc_lt
    ⟨(hcl_b c hc).1.trans (hpre_b _ (k_reg_lt_reg 29 4 47 hc4 rfl)),
     (hcl_b c hc).2.1.trans (hpre_b _ (k_reg_lt_reg 33 4 47 hc4 rfl)),
     (hcl_b c hc).2.2.trans (hpre_b _ (k_reg_lt_reg 37 4 47 hc4 rfl))⟩
  have har_old : ∀ k < alen.toNat,
      scrc[4224 + 47 * mv.toNat + k]? = scra[4224 + 47 * mv.toNat + k]? := fun k hk =>
    (hhi_b _ (k_reg_ge_base 41 47 rfl)).trans (hpre_b _ (Nat.add_lt_add_left hk _))
  obtain ⟨hsz_a, hlit_a, horig_ac⟩ := dk6_cl_orig_of_eq hmv_c honc_c hinva.2.1
    (fun c hc => by rw [hmv_a]; exact hcl_old c (hnc_a ▸ hc))
    (fun k hk => by rw [hmv_a]; exact har_old k (hal_a ▸ hk))
  have hsz_old : ∀ c < nc.toNat, dk6Sz scrc c = dk6Sz scra c :=
    fun c hc => hsz_a c (hnc_a.symm ▸ hc)
  have hoff_old : ∀ c < nc.toNat, dk6Off scrc c = dk6Off scra c := fun c hc => by
    dsimp only [dk6Off]; rw [hmv_c, hmv_a, (hcl_old c hc).1]
  have haux_old : ∀ c < nc.toNat, dk6Aux scrc c = dk6Aux scra c := fun c hc => by
    dsimp only [dk6Aux]; rw [hmv_c, hmv_a, (hcl_old c hc).2.2]
  have hlrn_old : ∀ c < nc.toNat, dk6IsLrn scrc c = dk6IsLrn scra c := fun c hc => by
    dsimp only [dk6IsLrn, dk6Meta]; rw [hmv_c, hmv_a, (hcl_old c hc).2.1]
  have hend_old : ∀ c < nc.toNat, dk6End scrc c = dk6End scra c := fun c hc => by
    dsimp only [dk6End]; rw [hoff_old c hc, hsz_old c hc, haux_old c hc]
    have hmeta : dk6Meta scrc c = dk6Meta scra c := by
      dsimp only [dk6Meta]; rw [hmv_c, hmv_a, (hcl_old c hc).2.1]
    rw [hmeta]
  have hlit_old : ∀ c < nc.toNat, ∀ k < dk6Sz scra c, dk6Lit scrc c k = dk6Lit scra c k :=
    fun c hc => hlit_a c (hnc_a.symm ▸ hc)
  have hant_old : ∀ c < nc.toNat, dk6IsLrn scra c → ∀ j < dk6Aux scra c,
      dk6Ant scrc c j = dk6Ant scra c j := fun c hc hlrn j hj => by
    have hend_le : dk6End scra c ≤ alen.toNat := by
      have := (hinva.2.1.2.2.1 c (hnc_a.symm ▸ hc)).1; rwa [hal_a] at this
    dsimp only [dk6Ant]; rw [hmv_c, hmv_a, hoff_old c hc, hsz_old c hc,
      Nat.add_assoc (4224 + 47 * mv.toNat), Nat.add_assoc (4224 + 47 * mv.toNat),
      har_old _ (dk6_off_sz_add_lt_of_end hend_le hlrn hj)]
  have hsat_old : ∀ β c, c < nc.toNat → (dk6Sat β scrc c ↔ dk6Sat β scra c) := fun β c hc => by
    dsimp only [dk6Sat]; constructor <;> rintro ⟨k, hk, hev⟩
    · rw [hsz_old c hc] at hk; exact ⟨k, hk, by rw [← hlit_old c hc k hk]; exact hev⟩
    · exact ⟨k, by rw [hsz_old c hc]; exact hk, by rw [hlit_old c hc k hk]; exact hev⟩
  have hcm_lrn : ((nkl ||| 1073741824#32) &&& 1073741824#32) ≠ 0#32 := fun h0 => by
    have h1 := congrArg (fun v => v.getLsbD 30) h0; simp at h1
  have hsz_nc : dk6Sz scrc nc.toNat = nkl.toNat := by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv_c, hmv_a, hmt_nc, Option.getD_some]
    exact congrArg BitVec.toNat hcm_sz_bv
  have hlrn_nc : dk6IsLrn scrc nc.toNat := by
    dsimp only [dk6IsLrn, dk6Meta]; rw [hmv_c, hmv_a, hmt_nc, Option.getD_some]; exact hcm_lrn
  have hoff_nc : dk6Off scrc nc.toNat = alen.toNat := by
    dsimp only [dk6Off]; rw [hmv_c, hmv_a, hof_nc, Option.getD_some]
  have haux_nc : dk6Aux scrc nc.toNat = nres.toNat := by
    dsimp only [dk6Aux]; rw [hmv_c, hmv_a, hax_nc, Option.getD_some]
  have hlit_nc : ∀ k < nkl.toNat,
      dk6Lit scrc nc.toNat k = (scra[4224 + 8 * mv.toNat + k]?.getD 0#32).toNat := fun k hk => by
    dsimp only [dk6Lit]; rw [hmv_c, hmv_a, hoff_nc,
      hhi_b _ (Nat.le_trans (k_reg_ge_base 41 47 rfl) (Nat.le_add_right _ _)), hkl_cp k hk]
  have hant_nc : ∀ r < nres.toNat,
      dk6Ant scrc nc.toNat r = (scra[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat := fun r hr => by
    dsimp only [dk6Ant]; rw [hmv_c, hmv_a, hoff_nc, hsz_nc,
      hhi_b _ (Nat.le_trans (k_reg_ge_base 41 47 rfl)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))), hres_cp r hr]
  have hnc_le_c : (scra[fkhNc]?.getD 0#32).toNat ≤ (scrc[fkhNc]?.getD 0#32).toNat := by
    rw [hnc_a]; unfold fkhNc; rw [hnc_c, Option.getD_some, hnc1]; exact Nat.le_succ _
  have hcl_c : DefK6ClausesOk scrc := by
    refine ⟨by rw [hnv_c, hmv_c]; exact hinva.2.1.1,
      by rw [honc_c]; exact Nat.le_trans hinva.2.1.2.1 hnc_le_c,
      fun c hc => ?_, fun c1 c2 h12 h2 => ?_⟩
    · unfold fkhNc at hc; rw [hnc_c, Option.getD_some, hnc1] at hc
      by_cases hlt : c < nc.toNat
      · have h0 := hinva.2.1.2.2.1 c (hnc_a.symm ▸ hlt)
        refine ⟨by rw [hend_old c hlt]; unfold fkhAlen; rw [hal_c, Option.getD_some, hal_sum]
                   have h1 := h0.1; rw [hal_a] at h1
                   exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ _)
                     (Nat.le_add_right _ _)),
          fun k hk => by
            rw [hsz_old c hlt] at hk; rw [hlit_old c hlt k hk, hnv_c]; exact h0.2.1 k hk,
          by rw [honc_c, hlrn_old c hlt]; exact h0.2.2.1,
          fun hlrn => by
            rw [hlrn_old c hlt] at hlrn; have ha0 := h0.2.2.2 hlrn
            refine ⟨fun j hj => by
                rw [haux_old c hlt] at hj; rw [hant_old c hlt hlrn j hj]; exact ha0.1 j hj,
              fun β hβ => (hsat_old β c hlt).mpr (ha0.2 β fun j hj => by
                have h1 := hβ j (by rw [haux_old c hlt]; exact hj)
                rw [hant_old c hlt hlrn j hj] at h1
                exact (hsat_old β _ (Nat.lt_trans (ha0.1 j hj) hlt)).mp h1)⟩⟩
      · have hceq : c = nc.toNat := n_eq_of_lt_succ hc hlt; subst hceq
        refine ⟨by dsimp only [dk6End]; rw [hoff_nc, hsz_nc, haux_nc]
                   have hite : (if (dk6Meta scrc nc.toNat &&& 0x40000000#32) ≠ 0#32
                       then nres.toNat else 0) = nres.toNat :=
                     ite_eq_left_iff.mpr fun h => absurd hlrn_nc h
                   unfold fkhAlen; rw [hite, hal_c, Option.getD_some, hal_sum]; exact Nat.le_refl _,
          fun k hk => by
            rw [hsz_nc] at hk; rw [hlit_nc k hk, hnv_c]
            have := hkl_lt k hk; rwa [hmv_a] at this,
          by rw [honc_c]; constructor
             · intro hlt_o; have h1 := hinva.2.1.2.1; rw [hnc_a] at h1
               exact absurd (Nat.lt_of_lt_of_le hlt_o h1) (Nat.lt_irrefl _)
             · intro hn; exact absurd hlrn_nc hn,
          fun _ => ⟨fun r hr => by
              rw [haux_nc] at hr; rw [hant_nc r hr]
              have := hres_lt r hr; rwa [hmv_a, hnc_a] at this,
            fun β hβ => by
              have hβ' : ∀ r < nres.toNat,
                  dk6Sat β scra (scra[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat := fun r hr => by
                have h1 := hβ r (by rw [haux_nc]; exact hr); rw [hant_nc r hr] at h1
                exact (hsat_old β _ (by have := hres_lt r hr; rwa [hmv_a, hnc_a] at this)).mp h1
              obtain ⟨k, hk, hev⟩ := hent β (by simpa only [hmv_a] using hβ')
              exact ⟨k, by rw [hsz_nc]; exact hk, by rw [hlit_nc k hk]; rwa [hmv_a] at hev⟩⟩⟩
    · unfold fkhNc at h2; rw [hnc_c, Option.getD_some, hnc1] at h2
      by_cases hlt2 : c2 < nc.toNat
      · rw [hend_old c1 (Nat.lt_trans h12 hlt2), hoff_old c2 hlt2]
        exact hinva.2.1.2.2.2 c1 c2 h12 (hnc_a.symm ▸ hlt2)
      · have hc2 : c2 = nc.toNat := n_eq_of_lt_succ h2 hlt2; subst hc2
        rw [hend_old c1 h12, hoff_nc]
        have := (hinva.2.1.2.2.1 c1 (hnc_a.symm ▸ h12)).1; rwa [hal_a] at this
  have hnv_le : (scra[fkhNv]?.getD 0#32).toNat ≤ mv.toNat := by
    have := hinva.2.1.1; rwa [hmv_a] at this
  have hte_le := Nat.le_trans hinva.2.2.2.2.1.1 hnv_le
  have hu_c : DefK6UnitsOk scrc :=
    dk6_units_congr hmv_c hnc_le_c (hhdr fkhNunits rfl)
      (fun _ hu => by
        have hnu_le := hinva.2.2.1.1; rw [hmv_a] at hnu_le ⊢
        exact hhi_reg 41 2 (Nat.lt_of_lt_of_le hu hnu_le) rfl rfl)
      (fun c hc => by rw [hmv_a, hnc_a] at *; rw [(hcl_old c hc).2.1]) hinva.2.2.1
  have hw_c : ∃ chains, DefK6WatchesOkWith scrc chains ∧
      2 * nc.toNat ∉ chains.flatten ∧ 2 * nc.toNat + 1 ∉ chains.flatten := by
    obtain ⟨chains, hch⟩ := hinva.2.2.2.1
    have hnot_w : ∀ w, 2 * nc.toNat ≤ w → w ∉ chains.flatten := fun w hw hmem => by
      obtain ⟨ch, hch_mem, hw_in⟩ := List.mem_flatten.mp hmem
      obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hch_mem
      have hinfo := (hch.2.2.2.1 l (hch.1 ▸ hl) w
        (by rw [List.getElem?_eq_getElem hl, Option.getD_some]; exact hw_in)).1
      rw [hnc_a] at hinfo; exact Nat.not_lt.mpr hw hinfo
    refine ⟨chains, dk6_watches_congr hmv_c hnv_c hnc_le_c
      (fun _ hl => by
        rw [hmv_a]; have hl2 := Nat.lt_of_lt_of_le hl (n_mul2_le hnv_le)
        exact ⟨hlo_reg 11 2 hl2 rfl, hhi_reg 45 2 hl2 rfl rfl⟩)
      (fun w hw => by
        rw [hmv_a, hnc_a] at *
        have hw8 : w < 8 * mv.toNat := by
          have := Nat.lt_trans hw (Nat.mul_lt_mul_of_pos_left hnc_lt (d_true (p := 0 < 2) rfl))
          rwa [← Nat.mul_assoc] at this
        exact ⟨hlo_reg 13 8 hw8 rfl, hlo_reg 21 8 hw8 rfl⟩)
      (fun c hc => by
        rw [hnc_a] at hc
        exact ⟨hsz_old c hc, fun hge =>
          ⟨hlit_old c hc 0 (Nat.lt_of_lt_of_le (d_true rfl) hge),
           hlit_old c hc 1 (Nat.lt_of_lt_of_le (d_true rfl) hge)⟩⟩)
      hch, hnot_w _ (Nat.le_refl _), hnot_w _ (Nat.le_succ _)⟩
  have htr_c : DefK6TrailOk scrc :=
    dk6_trail_congr hmv_c hnv_c hnc_le_c (hhdr fkhLvl rfl) (hhdr fkhTrlEnd rfl) (hhdr fkhIncons rfl)
      (fun _ hv => by
        rw [hmv_a]; have hvm := Nat.lt_of_lt_of_le hv hnv_le
        exact ⟨hlo _ (k_reg0_lt_base 29 hvm rfl) (k_hdr_ne_base rfl) (k_hdr_ne_base rfl),
          hlo _ (k_reg1_lt_base 29 hvm rfl) (k_hdr_ne_add rfl) (k_hdr_ne_add rfl)⟩)
      (fun _ hi => by rw [hmv_a]; exact hlo_reg 5 1 (k_mul1 (Nat.lt_of_lt_of_le hi hte_le)) rfl)
      (fun _ hl => by rw [hmv_a]; exact hlo_reg 9 2 (Nat.lt_of_lt_of_le hl (n_mul2_le hnv_le)) rfl)
      (fun c hc => by
        rw [hnc_a] at hc
        exact ⟨hsz_old c hc, fun j hj => ⟨j, hj, hlit_old c hc j hj⟩,
          fun _ h => by rcases h with ⟨m, hm, hlm⟩
                        exact ⟨m, hsz_old c hc ▸ hm, hlit_old c hc m hm ▸ hlm⟩⟩)
      hinva.2.2.2.2.1
  have hfl_c : DefK6FlagsClean scrc :=
    dk6_flagsClean_congr hmv_c hnv_c
      (fun _ hv => by rw [hmv_a, hlo_reg 6 1 (k_mul1 (Nat.lt_of_lt_of_le hv hnv_le)) rfl])
      hinva.2.2.2.2.2
  exact ⟨hcl_c, hu_c, hw_c, htr_c, hfl_c, dk6_origPres_trans horiga horig_ac,
    hsz_nc, hlit_nc, fun idx hlt h1 h2 => hlo idx hlt h2 h1⟩

/-- Semantic preservation across `D7c` unit push (`nkl = 1`, `nu < 2 * mv`). -/
private theorem dk6_inv_of_ana_unit_push {scr0 scrc : List (BitVec 32)}
    {mv nc nu : BitVec 32} (hok : FidK6BufOk scrc)
    (hmv : scrc[fkhMaxV]?.getD 0#32 = mv) (hnc_gt : nc.toNat < (scrc[fkhNc]?.getD 0#32).toNat)
    (hnu : scrc[fkhNunits]?.getD 0#32 = nu) (hnu_lt : nu.toNat < 2 * mv.toNat)
    (hsz1 : dk6Sz scrc nc.toNat = 1)
    (hinv : DefK6Inv scrc) (horig : DefK6OrigPres scr0 scrc) :
    let scrd := (scrc.set (4224 + 41 * mv.toNat + nu.toNat) nc).set 4211 (nu + 1#32)
    DefK6Inv scrd ∧ DefK6OrigPres scr0 scrd ∧
    dk6Sz scrd nc.toNat = 1 ∧ dk6Lit scrd nc.toNat 0 = dk6Lit scrc nc.toNat 0 ∧
    (∀ idx < 4224 + 29 * mv.toNat, idx ≠ fkhNunits → scrd[idx]? = scrc[idx]?) := by
  intro scrd
  have hfit := fidK6BufOk_fit hok; rw [hmv] at hfit
  have hmv_hi := fidK6BufOk_mv_hi hok; rw [hmv] at hmv_hi
  have hnc_le := fidK6BufOk_nc_le hok; rw [hmv] at hnc_le
  have hnu1 : (nu + 1#32).toNat = nu.toNat + 1 :=
    scr_bv32_add1 (n_succ_lt_u32 2 hnu_lt hmv_hi rfl)
  have hne : ∀ idx, idx ≠ 4211 → idx ≠ 4224 + 41 * mv.toNat + nu.toNat →
      scrd[idx]? = scrc[idx]? := by
    intro idx h1 h2; dsimp only [scrd]
    rw [List.getElem?_set_ne h1.symm, List.getElem?_set_ne h2.symm]
  have hne_hdr : ∀ i, decide (i < 4224 ∧ i ≠ 4211) = true → scrd[i]? = scrc[i]? :=
    fun i h => hne i (d_true h).2 (k_hdr_ne_reg (d_true h).1)
  have hne_lo_reg : ∀ (k c : Nat) {x : Nat}, x < c * mv.toNat → decide (k + c ≤ 41) = true →
      scrd[4224 + k * mv.toNat + x]? = scrc[4224 + k * mv.toNat + x]? := fun k c {_} hx hk =>
    hne _ (k_hdr_ne_add rfl) (k_reg_ne_lo k c 41 hx hk)
  have hne_hi_reg : ∀ (k : Nat) {x : Nat}, decide (43 ≤ k) = true →
      scrd[4224 + k * mv.toNat + x]? = scrc[4224 + k * mv.toNat + x]? := fun k {_} hk =>
    hne _ (k_hdr_ne_add rfl) (k_reg_ne_hi 41 2 k hnu_lt hk)
  have hmv_d : scrd[fkhMaxV]? = scrc[fkhMaxV]? := hne_hdr fkhMaxV rfl
  have hnv_d : scrd[fkhNv]? = scrc[fkhNv]? := hne_hdr fkhNv rfl
  have hnc_d : scrd[fkhNc]? = scrc[fkhNc]? := hne_hdr fkhNc rfl
  have hcl_eq : ∀ c < (scrc[fkhNc]?.getD 0#32).toNat,
      scrd[4224 + 29 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrc[4224 + 29 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scrd[4224 + 33 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrc[4224 + 33 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scrd[4224 + 37 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrc[4224 + 37 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? := fun c hc => by
    rw [hmv]; have hc4 := Nat.lt_of_lt_of_le hc hnc_le
    exact ⟨hne_lo_reg 29 4 hc4 rfl, hne_lo_reg 33 4 hc4 rfl, hne_lo_reg 37 4 hc4 rfl⟩
  have har_eq : ∀ k < (scrc[fkhAlen]?.getD 0#32).toNat,
      scrd[4224 + 47 * (scrc[fkhMaxV]?.getD 0#32).toNat + k]? =
        scrc[4224 + 47 * (scrc[fkhMaxV]?.getD 0#32).toNat + k]? := fun _ _ => by
    rw [hmv]; exact hne_hi_reg 47 rfl
  obtain ⟨hsz_eq, hlit_eq, horig_cd⟩ :=
    dk6_cl_orig_of_eq hmv_d (hne_hdr fkhOrigNc rfl) hinv.2.1 hcl_eq har_eq
  have hbuf_d : FidK6BufOk scrd :=
    fidK6BufOk_of_pres hok (by dsimp only [scrd]; rw [List.length_set, List.length_set])
      hmv_d hnc_d (hne_hdr fkhAlen rfl) (hne_hdr fkhAcap rfl)
      (fun c hc => ⟨(hcl_eq c hc).1, by rw [(hcl_eq c hc).2.1], by rw [(hcl_eq c hc).2.1],
        (hcl_eq c hc).2.2⟩)
  have hcl_d : DefK6ClausesOk scrd :=
    dk6_clauses_congr hmv_d hnv_d hnc_d (hne_hdr fkhOrigNc rfl) (hne_hdr fkhAlen rfl) hcl_eq
      har_eq hinv.2.1
  have h4211_d : scrd[fkhNunits]? = some (nu + 1#32) := by
    dsimp only [scrd, fkhNunits]; apply List.getElem?_set_self
    rw [List.length_set]; exact k_hdr_lt hfit rfl
  have hu_d : DefK6UnitsOk scrd := by
    refine ⟨by rw [h4211_d, Option.getD_some, hmv_d, hmv, hnu1]; exact Nat.succ_le_of_lt hnu_lt,
      fun ui hui => ?_⟩
    rw [h4211_d, Option.getD_some, hnu1] at hui; rw [hmv_d, hmv, hnc_d]
    by_cases hlt : ui < nu.toNat
    · have h0 := hinv.2.2.1.2 ui (by rw [hnu]; exact hlt); rw [hmv] at h0
      rw [hne _ (k_hdr_ne_add rfl) (k_reg_same_ne (Nat.ne_of_lt hlt))]
      exact ⟨h0.1, by rw [hsz_eq _ h0.1]; exact h0.2⟩
    · have hui_eq : ui = nu.toNat := n_eq_of_lt_succ hui hlt; subst hui_eq
      have hget : scrd[4224 + 41 * mv.toNat + nu.toNat]? = some nc := by
        dsimp only [scrd]; rw [List.getElem?_set_ne (k_hdr_ne_reg (d_true rfl))]
        exact List.getElem?_set_self (k_reg_lt_len 41 2 hnu_lt hfit rfl)
      rw [hget, Option.getD_some]; exact ⟨hnc_gt, by rw [hsz_eq _ hnc_gt]; exact hsz1⟩
  have hnv_le := hinv.2.1.1; rw [hmv] at hnv_le
  have hte_le := Nat.le_trans hinv.2.2.2.2.1.1 hnv_le
  have hw_d : DefK6WatchesOk scrd := hinv.2.2.2.1.elim fun chs hch =>
    ⟨chs, dk6_watches_congr hmv_d hnv_d (by rw [hnc_d]; exact Nat.le_refl _)
      (fun _ hl => by
        rw [hmv]; have hl2 := Nat.lt_of_lt_of_le hl (n_mul2_le hnv_le)
        exact ⟨hne_lo_reg 11 2 hl2 rfl, hne_hi_reg 45 rfl⟩)
      (fun w hw => by
        rw [hmv]; have hw8 : w < 8 * mv.toNat := by
          have := Nat.lt_of_lt_of_le hw (n_mul2_le hnc_le); rwa [← Nat.mul_assoc] at this
        exact ⟨hne_lo_reg 13 8 hw8 rfl, hne_lo_reg 21 8 hw8 rfl⟩)
      (fun c hc => ⟨hsz_eq c hc, fun hge =>
        ⟨hlit_eq c hc 0 (Nat.lt_of_lt_of_le (d_true rfl) hge),
         hlit_eq c hc 1 (Nat.lt_of_lt_of_le (d_true rfl) hge)⟩⟩) hch⟩
  have htr_d : DefK6TrailOk scrd :=
    dk6_trail_congr hmv_d hnv_d (by rw [hnc_d]; exact Nat.le_refl _)
      (hne_hdr fkhLvl rfl) (hne_hdr fkhTrlEnd rfl) (hne_hdr fkhIncons rfl)
      (fun _ hv => by
        rw [hmv]; have hvm := Nat.lt_of_lt_of_le hv hnv_le
        exact ⟨hne _ (k_hdr_ne_base rfl)
            (Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_reg0_lt_base 41 hvm rfl) (Nat.le_add_right _ _))),
          hne _ (k_hdr_ne_add rfl)
            (Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_reg1_lt_base 41 hvm rfl) (Nat.le_add_right _ _)))⟩)
      (fun _ hi => by rw [hmv]; exact hne_lo_reg 5 1 (k_mul1 (Nat.lt_of_lt_of_le hi hte_le)) rfl)
      (fun _ hl => by rw [hmv]; exact hne_lo_reg 9 2 (Nat.lt_of_lt_of_le hl (n_mul2_le hnv_le)) rfl)
      (fun c hc => ⟨hsz_eq c hc, fun j hj => ⟨j, hj, hlit_eq c hc j hj⟩,
        fun _ h => by rcases h with ⟨m, hm, hlm⟩
                      exact ⟨m, hsz_eq c hc ▸ hm, hlit_eq c hc m hm ▸ hlm⟩⟩)
      hinv.2.2.2.2.1
  have hfl_d : DefK6FlagsClean scrd :=
    dk6_flagsClean_congr hmv_d hnv_d
      (fun _ hv => by rw [hmv, hne_lo_reg 6 1 (k_mul1 (Nat.lt_of_lt_of_le hv hnv_le)) rfl])
      hinv.2.2.2.2.2
  exact ⟨⟨hbuf_d, hcl_d, hu_d, hw_d, htr_d, hfl_d⟩, dk6_origPres_trans horig horig_cd,
    by rw [hsz_eq _ hnc_gt]; exact hsz1, hlit_eq _ hnc_gt 0 (hsz1.symm ▸ d_true rfl),
    fun idx hlt h1 => hne idx h1 (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt (k_reg_ge_base 29 41 rfl)))⟩

/-- Semantic preservation across `kissat_def_kitten_watch` for the new learned clause `nc`. -/
private theorem dk6_inv_of_ana_watch {scr0 scrc scrd : List (BitVec 32)}
    {mv nc l0 l1 nkl : BitVec 32}
    (hok_d : FidK6BufOk scrd)
    (hmv : scrc[fkhMaxV]?.getD 0#32 = mv) (hnc_gt : nc.toNat < (scrc[fkhNc]?.getD 0#32).toNat)
    (hl0 : l0.toNat = dk6Lit scrc nc.toNat 0) (hl1 : l1.toNat = dk6Lit scrc nc.toNat 1)
    (hl0_lt : l0.toNat < 2 * (scrc[fkhNv]?.getD 0#32).toNat)
    (hl1_lt : l1.toNat < 2 * (scrc[fkhNv]?.getD 0#32).toNat)
    (hsz_eq : dk6Sz scrc nc.toNat = nkl.toNat) (hnkl_ge2 : 2 ≤ nkl.toNat)
    (hcl : DefK6ClausesOk scrc) (hu : DefK6UnitsOk scrc) (htr : DefK6TrailOk scrc)
    (hfl : DefK6FlagsClean scrc) (horig : DefK6OrigPres scr0 scrc)
    (hch_ex : ∃ chains, DefK6WatchesOkWith scrc chains ∧
      2 * nc.toNat ∉ chains.flatten ∧ 2 * nc.toNat + 1 ∉ chains.flatten)
    (hfr : ∀ idx < scrc.length,
      (idx < 4224 + 11 * mv.toNat ∨
        (4224 + 29 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
        4224 + 47 * mv.toNat ≤ idx) → scrd[idx]? = scrc[idx]?)
    (hwp : DefK6WatchPost scrc nc l0 l1 nkl scrd) (hfit : 4224 + 47 * mv.toNat ≤ scrc.length)
    (hfit_ac : 4224 + 47 * mv.toNat + (scrc[fkhAcap]?.getD 0#32).toNat ≤ scrc.length) :
    DefK6Inv scrd ∧ DefK6OrigPres scr0 scrd ∧
    dk6Sz scrd nc.toNat = nkl.toNat ∧
    (∀ k < nkl.toNat, dk6Lit scrd nc.toNat k = dk6Lit scrc nc.toNat k) ∧
    (∀ idx < 4224 + 11 * mv.toNat, scrd[idx]? = scrc[idx]?) := by
  have hfr_lo : ∀ idx < 4224 + 11 * mv.toNat, scrd[idx]? = scrc[idx]? := fun idx hlt =>
    hfr idx (Nat.lt_of_lt_of_le hlt (Nat.le_trans (k_base_le_base 11 47 rfl) hfit)) (Or.inl hlt)
  have hfr_hdr : ∀ i, decide (i < 4224) = true → scrd[i]? = scrc[i]? :=
    fun i hi => hfr_lo i (k_hdr_lt_kbase (d_true hi))
  have hfr_mid : ∀ (k c : Nat) {x : Nat}, x < c * mv.toNat → decide (29 ≤ k) = true →
      decide (k + c ≤ 45) = true →
      scrd[4224 + k * mv.toNat + x]? = scrc[4224 + k * mv.toNat + x]? := fun k c {_} hx h1 h2 =>
    hfr _ (Nat.lt_of_lt_of_le (k_reg_lt_base k c 45 hx h2)
      (Nat.le_trans (k_base_le_base 45 47 rfl) hfit))
      (Or.inr (Or.inl ⟨k_reg_ge_base 29 k h1, k_reg_lt_base k c 45 hx h2⟩))
  have hmv_d : scrd[fkhMaxV]? = scrc[fkhMaxV]? := hfr_hdr fkhMaxV rfl
  have hnv_d : scrd[fkhNv]? = scrc[fkhNv]? := hfr_hdr fkhNv rfl
  have hnc_d : scrd[fkhNc]? = scrc[fkhNc]? := hfr_hdr fkhNc rfl
  have hnc_le : (scrc[fkhNc]?.getD 0#32).toNat ≤ 4 * mv.toNat := by
    have := fidK6BufOk_nc_le hok_d; rwa [hmv_d, hnc_d, hmv] at this
  have hcl_eq : ∀ c < (scrc[fkhNc]?.getD 0#32).toNat,
      scrd[4224 + 29 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrc[4224 + 29 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scrd[4224 + 33 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrc[4224 + 33 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scrd[4224 + 37 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrc[4224 + 37 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? := fun c hc => by
    rw [hmv]; have hc4 := Nat.lt_of_lt_of_le hc hnc_le
    exact ⟨hfr_mid 29 4 hc4 rfl rfl, hfr_mid 33 4 hc4 rfl rfl, hfr_mid 37 4 hc4 rfl rfl⟩
  have har_eq : ∀ k < (scrc[fkhAlen]?.getD 0#32).toNat,
      scrd[4224 + 47 * (scrc[fkhMaxV]?.getD 0#32).toNat + k]? =
        scrc[4224 + 47 * (scrc[fkhMaxV]?.getD 0#32).toNat + k]? := fun _ hk => by
    have hal_le : (scrc[fkhAlen]?.getD 0#32).toNat ≤ (scrc[fkhAcap]?.getD 0#32).toNat := by
      have := fidK6BufOk_alen_le hok_d; rwa [hfr_hdr fkhAlen rfl, hfr_hdr fkhAcap rfl] at this
    rw [hmv]; exact hfr _ (k_ar_lt_len (Nat.lt_of_lt_of_le hk hal_le) hfit_ac)
      (Or.inr (Or.inr (Nat.le_add_right _ _)))
  obtain ⟨hsz_c, hlit_c, horig_cd⟩ :=
    dk6_cl_orig_of_eq hmv_d (hfr_hdr fkhOrigNc rfl) hcl hcl_eq har_eq
  have hnv_le := hcl.1; rw [hmv] at hnv_le
  have hte_le := Nat.le_trans htr.1 hnv_le
  refine ⟨⟨hok_d,
      dk6_clauses_congr hmv_d hnv_d hnc_d (hfr_hdr fkhOrigNc rfl) (hfr_hdr fkhAlen rfl)
        hcl_eq har_eq hcl,
      dk6_units_congr hmv_d (by rw [hnc_d]; exact Nat.le_refl _) (hfr_hdr fkhNunits rfl)
        (fun _ hui => by
          have hnu_le := hu.1; rw [hmv] at hnu_le ⊢
          exact hfr_mid 41 2 (Nat.lt_of_lt_of_le hui hnu_le) rfl rfl)
        (fun c hc => by rw [(hcl_eq c hc).2.1]) hu,
      by obtain ⟨chains, hch, hne0, hne1⟩ := hch_ex
         exact ⟨dk6WatchChains chains l0.toNat l1.toNat nc.toNat,
           hwp chains hch hcl.1 hnc_gt hl0_lt hl1_lt (hsz_eq.symm ▸ hnkl_ge2)
             hsz_eq.symm hl0 hl1 hne0 hne1⟩,
      dk6_trail_congr hmv_d hnv_d (by rw [hnc_d]; exact Nat.le_refl _)
        (hfr_hdr fkhLvl rfl) (hfr_hdr fkhTrlEnd rfl) (hfr_hdr fkhIncons rfl)
        (fun _ hv => by
          rw [hmv]; have hvm := Nat.lt_of_lt_of_le hv hnv_le
          exact ⟨hfr_lo _ (k_reg0_lt_base 11 hvm rfl), hfr_lo _ (k_reg1_lt_base 11 hvm rfl)⟩)
        (fun _ hi => by
          rw [hmv]; have him := k_mul1 (Nat.lt_of_lt_of_le hi hte_le)
          exact hfr_lo _ (k_reg_lt_base 5 1 11 him rfl))
        (fun _ hl => by
          rw [hmv]; have hl2 := Nat.lt_of_lt_of_le hl (n_mul2_le hnv_le)
          exact hfr_lo _ (k_reg_lt_base 9 2 11 hl2 rfl))
        (fun c hc => ⟨hsz_c c hc, fun j hj => ⟨j, hj, hlit_c c hc j hj⟩,
          fun _ h => by rcases h with ⟨m, hm, hlm⟩
                        exact ⟨m, hsz_c c hc ▸ hm, hlit_c c hc m hm ▸ hlm⟩⟩) htr,
      dk6_flagsClean_congr hmv_d hnv_d (fun _ hv => by
        rw [hmv, hfr_lo _ (k_reg_lt_base 6 1 11 (k_mul1 (Nat.lt_of_lt_of_le hv hnv_le)) rfl)]) hfl⟩,
    dk6_origPres_trans horig horig_cd, by rw [hsz_c _ hnc_gt]; exact hsz_eq,
    fun k hk => hlit_c _ hnc_gt k (hsz_eq.symm ▸ hk), hfr_lo⟩

/-- After `backtrack(h, jlvl)`, establishes `DefK6AssignPre scre uip nc` and `DefK6OrigPres`. -/
private theorem dk6_assign_pre_after_bt {scr0 scrd scre : List (BitVec 32)}
    {mv nc uip jlvl nkl : BitVec 32} (_hok_e : FidK6BufOk scre)
    (hmv : scrd[fkhMaxV]?.getD 0#32 = mv) (hnc_gt : nc.toNat < (scrd[fkhNc]?.getD 0#32).toNat)
    (hinv_d : DefK6Inv scrd) (horig_d : DefK6OrigPres scr0 scrd)
    (huip_lt : uip.toNat < 2 * (scrd[fkhNv]?.getD 0#32).toNat)
    (hjlvl_lt : jlvl.toNat < (scrd[fkhLvl]?.getD 0#32).toNat)
    (huip_lvl : (scrd[4224 + uip.toNat / 2]?.getD 0#32).toNat = (scrd[fkhLvl]?.getD 0#32).toNat)
    (hjlvl_ex : jlvl = 0#32 ∨
      ∃ i < (scrd[fkhTrlEnd]?.getD 0#32).toNat,
        scrd[4224 + (scrd[4224 + 5 * mv.toNat + i]?.getD 0#32).toNat / 2]?.getD 0#32 = jlvl)
    (hnkl_lo : 1 ≤ nkl.toNat) (hsz_d : dk6Sz scrd nc.toNat = nkl.toNat)
    (hlit0 : dk6Lit scrd nc.toNat 0 = uip.toNat)
    (hlit_rest : ∀ k, 1 ≤ k → k < nkl.toNat →
      let l := dk6Lit scrd nc.toNat k
      (scrd[4224 + l / 2]?.getD 0#32).toNat ≤ jlvl.toNat ∧
      ∃ j < (scrd[fkhTrlEnd]?.getD 0#32).toNat,
        (scrd[4224 + 5 * mv.toNat + j]?.getD 0#32).toNat = l ^^^ 1)
    (hfr : ∀ idx < scrd.length,
      (idx < 4195 ∨ (4199 ≤ idx ∧ idx < 4202) ∨ (4203 ≤ idx ∧ idx < 4224) ∨
        (4224 + 2 * mv.toNat ≤ idx ∧ idx < 4224 + 9 * mv.toNat) ∨
        4224 + 11 * mv.toNat ≤ idx) → scre[idx]? = scrd[idx]?)
    (hbt : DefK6BtPost scrd jlvl scre) :
    DefK6AssignPre scre uip nc ∧ DefK6OrigPres scr0 scre ∧
    (∀ cid < (scrd[fkhNc]?.getD 0#32).toNat, dk6Sz scre cid = dk6Sz scrd cid) := by
  have hfit := fidK6BufOk_fit hinv_d.1; rw [hmv] at hfit
  have hnc_le := fidK6BufOk_nc_le hinv_d.1; rw [hmv] at hnc_le
  have hfr_lo : ∀ i, decide (i < 4195) = true → scre[i]? = scrd[i]? := fun i hi =>
    hfr i (k_hdr_lt hfit (decide_eq_true (n_lt_d (d_true hi) rfl))) (Or.inl (d_true hi))
  have hfr_hi : ∀ i, decide (4203 ≤ i ∧ i < 4224) = true → scre[i]? = scrd[i]? := fun i hi =>
    hfr i (k_hdr_lt hfit (decide_eq_true (d_true hi).2)) (Or.inr (Or.inr (Or.inl (d_true hi))))
  have hfr_ge11 : ∀ (k c : Nat) {x : Nat}, x < c * mv.toNat → decide (11 ≤ k) = true →
      decide (k + c ≤ 47) = true →
      scre[4224 + k * mv.toNat + x]? = scrd[4224 + k * mv.toNat + x]? := fun k c {_} hx h1 h2 =>
    hfr _ (k_reg_lt_len k c hx hfit h2) (Or.inr (Or.inr (Or.inr (Or.inr (k_reg_ge_base 11 k h1)))))
  have hmv_e : scre[fkhMaxV]? = scrd[fkhMaxV]? := hfr_hi fkhMaxV rfl
  have hnv_e : scre[fkhNv]? = scrd[fkhNv]? := hfr_lo fkhNv rfl
  have hnc_e : scre[fkhNc]? = scrd[fkhNc]? := hfr_lo fkhNc rfl
  have hcl_eq : ∀ c < (scrd[fkhNc]?.getD 0#32).toNat,
      scre[4224 + 29 * (scrd[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrd[4224 + 29 * (scrd[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scre[4224 + 33 * (scrd[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrd[4224 + 33 * (scrd[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scre[4224 + 37 * (scrd[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrd[4224 + 37 * (scrd[fkhMaxV]?.getD 0#32).toNat + c]? := fun c hc => by
    rw [hmv]; have hc4 := Nat.lt_of_lt_of_le hc hnc_le
    exact ⟨hfr_ge11 29 4 hc4 rfl rfl, hfr_ge11 33 4 hc4 rfl rfl, hfr_ge11 37 4 hc4 rfl rfl⟩
  have har_eq : ∀ k < (scrd[fkhAlen]?.getD 0#32).toNat,
      scre[4224 + 47 * (scrd[fkhMaxV]?.getD 0#32).toNat + k]? =
        scrd[4224 + 47 * (scrd[fkhMaxV]?.getD 0#32).toNat + k]? := fun _ hk => by
    rw [hmv]
    exact hfr _ (k_ar_lt_len (Nat.lt_of_lt_of_le hk (fidK6BufOk_alen_le hinv_d.1)) hfit)
      (Or.inr (Or.inr (Or.inr (Or.inr (k_reg_ge_base 11 47 rfl)))))
  obtain ⟨hsz_e, hlit_e, horig_de⟩ :=
    dk6_cl_orig_of_eq hmv_e (hfr_lo fkhOrigNc rfl) hinv_d.2.1 hcl_eq har_eq
  have hnv_le := hinv_d.2.1.1; rw [hmv] at hnv_le
  have hbt_res := hbt hinv_d.2.1 hinv_d.2.2.2.2.1 (by simpa only [hmv] using hjlvl_ex)
  have hnc_ne : nc ≠ 0xFFFFFFFF#32 := fun heq => by
    rw [heq] at hnc_gt
    have hmv_hi := fidK6BufOk_mv_hi hinv_d.1; rw [hmv] at hmv_hi
    have h1 := Nat.lt_of_lt_of_le hnc_gt (Nat.le_trans hnc_le (Nat.mul_le_mul_left 4 hmv_hi))
    exact Nat.not_lt.mpr (d_true (p := 4 * 8192 ≤ (0xFFFFFFFF#32 : BitVec 32).toNat) rfl) h1
  have huip_v0 := hbt_res.2.2.2.2.2 (uip.toNat / 2) (n_div2_lt huip_lt) (huip_lvl ▸ hjlvl_lt)
  have huip_val0 : scre[4224 + 9 * mv.toNat + uip.toNat]?.getD 0#32 = 0#32 := by
    rw [hmv] at huip_v0
    rcases n_eq_mul2_or uip.toNat with hp | hp
    · rw [hp]; exact huip_v0.1
    · rw [hp]; exact huip_v0.2
  refine ⟨⟨dk6_clauses_congr hmv_e hnv_e hnc_e (hfr_lo fkhOrigNc rfl) (hfr_hi fkhAlen rfl)
      hcl_eq har_eq hinv_d.2.1,
    dk6_units_congr hmv_e (by rw [hnc_e]; exact Nat.le_refl _) (hfr_hi fkhNunits rfl)
      (fun _ hu => by
        have hnu_le := hinv_d.2.2.1.1; rw [hmv] at hnu_le ⊢
        exact hfr_ge11 41 2 (Nat.lt_of_lt_of_le hu hnu_le) rfl rfl)
      (fun c hc => by rw [(hcl_eq c hc).2.1]) hinv_d.2.2.1,
    hinv_d.2.2.2.1.elim fun chs hch =>
    ⟨chs, dk6_watches_congr hmv_e hnv_e (by rw [hnc_e]; exact Nat.le_refl _)
      (fun _ hl => by
        rw [hmv]; have hl2 := Nat.lt_of_lt_of_le hl (n_mul2_le hnv_le)
        exact ⟨hfr_ge11 11 2 hl2 rfl rfl, hfr_ge11 45 2 hl2 rfl rfl⟩)
      (fun w hw => by
        rw [hmv]; have hw8 : w < 8 * mv.toNat := by
          have := Nat.lt_of_lt_of_le hw (n_mul2_le hnc_le); rwa [← Nat.mul_assoc] at this
        exact ⟨hfr_ge11 13 8 hw8 rfl rfl, hfr_ge11 21 8 hw8 rfl rfl⟩)
      (fun c hc => ⟨hsz_e c hc, fun hge =>
        ⟨hlit_e c hc 0 (Nat.lt_of_lt_of_le (d_true rfl) hge),
         hlit_e c hc 1 (Nat.lt_of_lt_of_le (d_true rfl) hge)⟩⟩) hch⟩,
    dk6_flagsClean_congr hmv_e hnv_e (fun _ hv => by
      rw [hmv]; have hvm := k_mul1 (Nat.lt_of_lt_of_le hv hnv_le)
      rw [hfr _ (k_reg_lt_len 6 1 hvm hfit rfl)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨k_reg_ge_base 2 6 rfl, k_reg_lt_base 6 1 9 hvm rfl⟩))))])
      hinv_d.2.2.2.2.2,
    by simp only [hnc_ne, ite_false]; exact hbt_res.1,
    by rw [hnv_e]; exact huip_lt, by rw [hmv_e, hmv]; exact huip_val0,
    Or.inr ⟨hnc_ne, by rw [hnc_e]; exact hnc_gt,
      ⟨0, by rw [hsz_e _ hnc_gt, hsz_d]; exact hnkl_lo,
        by rw [hlit_e _ hnc_gt 0 (hsz_d ▸ hnkl_lo)]; exact hlit0⟩,
      fun k hk hkne => ?_⟩⟩, dk6_origPres_trans horig_d horig_de, hsz_e⟩
  rw [hsz_e _ hnc_gt, hsz_d] at hk
  have hk_pos : 1 ≤ k := by
    by_cases h0 : k = 0
    · subst h0; rw [hlit_e _ hnc_gt 0 (hsz_d ▸ hnkl_lo), hlit0] at hkne; exact absurd rfl hkne
    · exact Nat.pos_of_ne_zero h0
  obtain ⟨hlvl_le, j, hj_te, htrl_j⟩ := hlit_rest k hk_pos hk
  have hj_te' : j < (scre[fkhTrlEnd]?.getD 0#32).toNat := by
    have hiff := hbt_res.2.2.2.2.1 j hj_te
    dsimp only at hiff; rw [hmv, htrl_j, fa1_nat_xor1_div2] at hiff; exact hiff.mp hlvl_le
  have htrj := hbt_res.2.2.2.1 j hj_te'; rw [hmv] at htrj
  exact ⟨j, hj_te', by rw [hmv_e, hmv, htrj, htrl_j, hlit_e _ hnc_gt k (hsz_d ▸ hk)]⟩

private theorem dk6_origPres_of_assign {scre scrf : List (BitVec 32)}
    (hcl : DefK6ClausesOk scre) (hfr : DefK6AssignFrame scre scrf) :
    DefK6OrigPres scre scrf := by
  have hhd_d : ∀ i, decide (i < 4224 ∧ i ≠ fkhNc ∧ i ≠ fkhTrlEnd ∧ i ≠ fkhUnass ∧
      i ≠ fkhTicks ∧ i ≠ fkhAlen ∧ i ≠ fkhNunits) = true → scrf[i]? = scre[i]? := fun i h =>
    have p := d_true h
    hfr.2.1 i p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
  exact (dk6_cl_orig_of_eq (hhd_d fkhMaxV rfl) (hhd_d fkhOrigNc rfl) hcl
    hfr.2.2.2.2.2.2.2.2.1 hfr.2.2.2.2.2.2.2.2.2).2.2

/-! ## 4. Callee Call Wrappers -/

public theorem fidAna_call_ana_cl {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {scr0 scra : List (BitVec 32)} {mv cid skip_v : BitVec 32} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [Ty.bool]} {Q : Post [Ty.bool]} {X : XPost}
    (hAna : Γ.Has "kissat_def_kitten_analyze_clause" (defKittenAnaClSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scr0)
    (h4214 : 4214 < scr0.length) (hmv_eq : scr0[4214]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m)
    (hk : FidAnaInv scr0 mv.toNat scra)
    (hK : ∀ (scrb : List (BitVec 32)) (mb : Mem 64),
      FidAnaInv scr0 mv.toNat scrb →
      (∀ idx < scra.length, idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
        (idx < 4224 + 6 * mv.toNat ∨ 4224 + 9 * mv.toNat ≤ idx) →
        (idx < 4224 + 43 * mv.toNat ∨ 4224 + 45 * mv.toNat ≤ idx) → scrb[idx]? = scra[idx]?) →
      DefK6AnaClPost scra cid skip_v scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → wp Γ Q X (k ()) mb) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_analyze_clause"
      (Arg.var hp, Arg.var cid, Arg.var skip_v, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hAna (hp, cid, skip_v, ()) m _ X
    ⟨h, scra, R, fidAnaInv_bufOk hok h4214 hmv_eq hmv_hi hk, by rw [hk.1]; exact hFr, hm,
      fun scrb mb hlb ha hsem hmb => ?_⟩)
  have hmv_nat : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv.toNat := by
    rw [hmv_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
    unfold fkhMaxV; rw [hk.2.2.2.2.2.1 4214 (d_true rfl) (d_true rfl), hmv_eq]
  exact hK scrb mb (fidAnaInv_of_ana_cl hk h4214 hmv_nat hmv_hi hlb ha)
    (by simpa only [hmva] using ha) hsem hmb

private theorem fidAna_call_backtrack {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {scr0 scra : List (BitVec 32)} {mv lvl : BitVec 32} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [Ty.bool]} {Q : Post [Ty.bool]} {X : XPost}
    (hBt : Γ.Has "kissat_def_kitten_backtrack" (fa1KittenBacktrackSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scra)
    (hmv_eq : scr0[4214]?.getD 0#32 = mv)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m)
    (hp_a : FidAnaPost scr0 mv.toNat scra)
    (hK : ∀ (scrb : List (BitVec 32)) (mb : Mem 64),
      FidAnaPost scr0 mv.toNat scrb → FidK6BufOk scrb →
      (∀ idx < scra.length,
        (idx < 4195 ∨ (4199 ≤ idx ∧ idx < 4202) ∨ (4203 ≤ idx ∧ idx < 4224) ∨
          (4224 + 2 * mv.toNat ≤ idx ∧ idx < 4224 + 9 * mv.toNat) ∨
          4224 + 11 * mv.toNat ≤ idx) → scrb[idx]? = scra[idx]?) →
      DefK6BtPost scra lvl scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → wp Γ Q X (k ()) mb) :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := []) "kissat_def_kitten_backtrack"
      (Arg.var hp, Arg.var lvl, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hBt (hp, lvl, ()) m _ X
    ⟨h, scra, R, hok, by rw [hp_a.1]; exact hFr, hm, fun scrb mb hlb hb hbt hmb => ?_⟩)
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
    unfold fkhMaxV; rw [hp_a.2.2.2.2.2.2.2.2.2.1, hmv_eq]
  have hfit := fidK6BufOk_fit hok; rw [hmva] at hfit; rw [hmva] at hb
  have hlt_a : ∀ i < 4224, i < scra.length := fun i hi => Nat.lt_of_lt_of_le hi
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hfit))
  obtain ⟨hp', hok'⟩ := fidAnaPost_of_pres_cl hp_a hok hmva hlb
    (fun i hi => hb i (hlt_a i (n_lt_d hi rfl)) (Or.inl hi))
    (hb 4199 (k_hdr_lt hfit rfl) (Or.inr (Or.inl ⟨d_true rfl, d_true rfl⟩)))
    (fun i h1 h2 => hb i (hlt_a i (Nat.lt_of_le_of_lt h2 (d_true rfl)))
      (Or.inr (Or.inr (Or.inl ⟨Nat.le_trans (d_true rfl) h1, Nat.lt_of_le_of_lt h2 (d_true rfl)⟩))))
    (fun i h1 h2 => hb i (hlt_a i (Nat.lt_of_le_of_lt h2 (d_true rfl)))
      (Or.inr (Or.inr (Or.inl ⟨Nat.le_trans (d_true rfl) h1, Nat.lt_of_le_of_lt h2 (d_true rfl)⟩))))
    (fun k hk cid hcid => by
      rcases hk with rfl | rfl | rfl
      · exact hb _ (k_reg_lt_len 29 4 hcid hfit rfl)
          (Or.inr (Or.inr (Or.inr (Or.inr (k_reg_ge_base 11 29 rfl)))))
      · exact hb _ (k_reg_lt_len 33 4 hcid hfit rfl)
          (Or.inr (Or.inr (Or.inr (Or.inr (k_reg_ge_base 11 33 rfl)))))
      · exact hb _ (k_reg_lt_len 37 4 hcid hfit rfl)
          (Or.inr (Or.inr (Or.inr (Or.inr (k_reg_ge_base 11 37 rfl))))))
  exact hK scrb mb hp' hok' hb hbt hmb

public theorem fidAna_call_mtf {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {scr0 scra : List (BitVec 32)} {mv v : BitVec 32} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [Ty.bool]} {Q : Post [Ty.bool]} {X : XPost}
    (hMtf : Γ.Has "kissat_def_kitten_mtf" (defKittenMtfSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scr0)
    (h4214 : 4214 < scr0.length) (hmv_eq : scr0[4214]?.getD 0#32 = mv) (hmv_hi : mv.toNat ≤ 8192)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m)
    (hk : FidAnaInv scr0 mv.toNat scra)
    (hK : ∀ (scrb : List (BitVec 32)) (mb : Mem 64),
      FidAnaInv scr0 mv.toNat scrb →
      (∀ idx < scra.length,
        (idx < 4200 ∨ idx = 4202 ∨ (4204 ≤ idx ∧ idx < 4224 + 2 * mv.toNat) ∨
          4224 + 5 * mv.toNat ≤ idx) → scrb[idx]? = scra[idx]?) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → wp Γ Q X (k ()) mb) :
    wp Γ Q X (Expr.call (as := [i64, i32]) (bs := []) "kissat_def_kitten_mtf"
      (Arg.var hp, Arg.var v, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hMtf (hp, v, ()) m _ X
    ⟨h, scra, R, fidAnaInv_bufOk hok h4214 hmv_eq hmv_hi hk, by rw [hk.1]; exact hFr, hm,
      fun scrb mb hlb hmt hmb => ?_⟩)
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
    unfold fkhMaxV; rw [hk.2.2.2.2.2.1 4214 (d_true rfl) (d_true rfl), hmv_eq]
  rw [hmva] at hmt
  have hpres : ∀ i, (i < 4200 ∨ (4204 ≤ i ∧ i < 4224 + 2 * mv.toNat) ∨ 4224 + 5 * mv.toNat ≤ i) →
      scrb[i]? = scra[i]? := fun i hc => by
    by_cases hlt : i < scra.length
    · rcases hc with h1 | h2 | h3
      · exact hmt i hlt (Or.inl h1)
      · exact hmt i hlt (Or.inr (Or.inr (Or.inl h2)))
      · exact hmt i hlt (Or.inr (Or.inr (Or.inr h3)))
    · rw [List.getElem?_eq_none (hlb ▸ Nat.le_of_not_lt hlt),
        List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
  refine hK scrb mb ⟨hlb.trans hk.1,
    fun i hi => by rw [hpres i (Or.inl (n_lt_d hi rfl))]; exact hk.2.1 i hi,
    by rw [hpres 4199 (Or.inl (d_true rfl))]; exact hk.2.2.1,
    fun i h1 h2 => by
      rw [hpres i (Or.inr (Or.inl ⟨Nat.le_trans (d_true rfl) h1, k_hdr_lt_kbase (n_lt_d h2 rfl)⟩))]
      exact hk.2.2.2.1 i h1 h2,
    by rw [hpres 4211 (Or.inr (Or.inl ⟨d_true rfl, k_hdr_lt_kbase (d_true rfl)⟩))]
       exact hk.2.2.2.2.1,
    fun i h1 h2 => by
      rw [hpres i (Or.inr (Or.inl ⟨Nat.le_trans (d_true rfl) h1, k_hdr_lt_kbase h2⟩))]
      exact hk.2.2.2.2.2.1 i h1 h2,
    fun i h1 h2 => by
      rw [hpres i (Or.inr (Or.inr (Nat.le_trans (k_base_le_base 5 29 rfl) h1)))]
      exact hk.2.2.2.2.2.2 i h1 h2⟩ hmt hmb

private theorem fidAna_call_watch {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {scr0 scra : List (BitVec 32)} {mv cid l0 l1 sz : BitVec 32} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [Ty.bool]} {Q : Post [Ty.bool]} {X : XPost}
    (hWatch : Γ.Has "kissat_def_kitten_watch" (defKittenWatchSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scra)
    (hmv_eq : scr0[4214]?.getD 0#32 = mv)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m)
    (hp_a : FidAnaPost scr0 mv.toNat scra)
    (hK : ∀ (scrb : List (BitVec 32)) (mb : Mem 64),
      FidAnaPost scr0 mv.toNat scrb → FidK6BufOk scrb →
      (∀ idx < scra.length,
        (idx < 4224 + 11 * mv.toNat ∨
          (4224 + 29 * mv.toNat ≤ idx ∧ idx < 4224 + 45 * mv.toNat) ∨
          4224 + 47 * mv.toNat ≤ idx) → scrb[idx]? = scra[idx]?) →
      DefK6WatchPost scra cid l0 l1 sz scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → wp Γ Q X (k ()) mb) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32, i32, i32]) (bs := []) "kissat_def_kitten_watch"
      (Arg.var hp, Arg.var cid, Arg.var l0, Arg.var l1, Arg.var sz, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hWatch (hp, cid, l0, l1, sz, ()) m _ X
    ⟨h, scra, R, hok, by rw [hp_a.1]; exact hFr, hm, fun scrb mb hlb hw hwp hmb => ?_⟩)
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
    unfold fkhMaxV; rw [hp_a.2.2.2.2.2.2.2.2.2.1, hmv_eq]
  have hfit := fidK6BufOk_fit hok; rw [hmva] at hfit; rw [hmva] at hw
  have hhdr : ∀ i < 4224, scrb[i]? = scra[i]? := fun i hi =>
    hw i (Nat.lt_of_lt_of_le hi
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hfit)))
      (Or.inl (k_hdr_lt_kbase hi))
  obtain ⟨hp', hok'⟩ := fidAnaPost_of_pres_cl hp_a hok hmva hlb
    (fun i hi => hhdr i (n_lt_d hi rfl)) (hhdr 4199 (d_true rfl))
    (fun i _ h2 => hhdr i (Nat.lt_of_le_of_lt h2 (d_true rfl)))
    (fun i _ h2 => hhdr i (Nat.lt_of_le_of_lt h2 (d_true rfl))) (fun k hk cid hcid => by
      rcases hk with rfl | rfl | rfl
      · exact hw _ (k_reg_lt_len 29 4 hcid hfit rfl)
          (Or.inr (Or.inl ⟨k_reg_ge_base 29 29 rfl, k_reg_lt_base 29 4 45 hcid rfl⟩))
      · exact hw _ (k_reg_lt_len 33 4 hcid hfit rfl)
          (Or.inr (Or.inl ⟨k_reg_ge_base 29 33 rfl, k_reg_lt_base 33 4 45 hcid rfl⟩))
      · exact hw _ (k_reg_lt_len 37 4 hcid hfit rfl)
          (Or.inr (Or.inl ⟨k_reg_ge_base 29 37 rfl, k_reg_lt_base 37 4 45 hcid rfl⟩)))
  exact hK scrb mb hp' hok' hw hwp hmb

private theorem fidAna_call_assign {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {scr0 scra : List (BitVec 32)} {mv lit rsn : BitVec 32} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [Ty.bool]} {Q : Post [Ty.bool]} {X : XPost}
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scra)
    (hmv_eq : scr0[4214]?.getD 0#32 = mv)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m)
    (hp_a : FidAnaPost scr0 mv.toNat scra)
    (hK : ∀ (scrb : List (BitVec 32)) (mb : Mem 64),
      FidAnaPost scr0 mv.toNat scrb → FidK6BufOk scrb →
      DefK6AssignFrame scra scrb →
      (DefK6AssignPre scra lit rsn → DefK6Inv scrb) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → wp Γ Q X (k ()) mb) :
    wp Γ Q X (Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_assign"
      (Arg.var hp, Arg.var lit, Arg.var rsn, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hAssign (hp, lit, rsn, ()) m _ X
    ⟨h, scra, R, hok, by rw [hp_a.1]; exact hFr, hm, fun scrb mb hokb hfr hsem hmb => ?_⟩)
  have hmva : (scra[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
    unfold fkhMaxV; rw [hp_a.2.2.2.2.2.2.2.2.2.1, hmv_eq]
  have hhd := hfr.2.1
  have hhd_d : ∀ i, decide (i < 4224 ∧ i ≠ fkhNc ∧ i ≠ fkhTrlEnd ∧ i ≠ fkhUnass ∧
      i ≠ fkhTicks ∧ i ≠ fkhAlen ∧ i ≠ fkhNunits) = true → scrb[i]? = scra[i]? := fun i h =>
    have p := d_true h
    hhd i p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
  have hcl := hfr.2.2.2.2.2.2.2.2.1; rw [hmva] at hcl
  refine hK scrb mb ⟨hfr.1.trans hp_a.1,
    fun i hi => by
      rw [hhd i (n_lt_d hi rfl) (Nat.ne_of_lt hi) (n_ne_lt_d hi rfl) (n_ne_lt_d hi rfl)
        (n_ne_lt_d hi rfl) (n_ne_lt_d hi rfl) (n_ne_lt_d hi rfl)]; exact hp_a.2.1 i hi,
    by rw [hhd_d 4194 rfl]; exact hp_a.2.2.1, Nat.le_trans hp_a.2.2.2.1 hfr.2.2.1,
    fun cid hcid => by
      rw [(hcl cid (Nat.lt_of_lt_of_le hcid hp_a.2.2.2.1)).2.2]; exact hp_a.2.2.2.2.1 cid hcid,
    by rw [hhd_d 4199 rfl]; exact hp_a.2.2.2.2.2.1,
    by rw [hhd_d 4205 rfl]; exact hp_a.2.2.2.2.2.2.1,
    by rw [hhd_d 4207 rfl]; exact hp_a.2.2.2.2.2.2.2.1,
    by rw [hhd_d 4213 rfl]; exact hp_a.2.2.2.2.2.2.2.2.1,
    by rw [hhd_d 4214 rfl]; exact hp_a.2.2.2.2.2.2.2.2.2.1,
    by rw [hhd_d 4215 rfl]; exact hp_a.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hhd_d 4216 rfl]; exact hp_a.2.2.2.2.2.2.2.2.2.2.2⟩ hokb hfr
    (fun hpre => (hsem hpre).1) hmb

public theorem fidAna_call_add_ticks {Γ : Env} {Fr : Fa1Frame} {h : FullHdr} {hp : BitVec 64}
    {R : Mem 64 → Prop} {scr0 scra : List (BitVec 32)} {mv : BitVec 32} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont [Ty.bool]} {Q : Post [Ty.bool]} {X : XPost}
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" (defKittenAddTicksSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hmin : fidK6MinLen ≤ scr0.length)
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m)
    (hk : FidAnaInv scr0 mv.toNat scra)
    (hK : ∀ (tk' : BitVec 32) (mb : Mem 64),
      FidAnaInv scr0 mv.toNat (scra.set fkhTicks tk') →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf (scra.set fkhTicks tk') ⋆ R) mb →
      wp Γ Q X (k ()) mb) :
    wp Γ Q X (Expr.call (as := [i64, i64]) (bs := []) "kissat_def_kitten_add_ticks"
      (Arg.var hp, Arg.imm 1, PUnit.unit) k) m := by
  refine wp_call_of_spec _ _ (hTicks (hp, 1#64, ()) m _ X
    ⟨h, scra, R, by rw [hk.1]; exact hmin, by rw [hk.1]; exact hFr, hm, fun tk' mb hmb => ?_⟩)
  exact hK tk' mb (fidAnaInv_eq_set rfl (Or.inl rfl) hk) hmb

/-! ## 5. Commit Helper (`fidAnaCommitExpr` & `fidAna_commit_wp`) -/

@[expose] public noncomputable def fidAnaCommitExpr (pScr cHdr : BitVec 64)
    (mv nres nkl nc alen uip jlvl : BitVec 32) : Expr Val Cont [Ty.bool] :=
  let o_mv2 : BitVec 32 := mv <<< 1
  let o_kl : BitVec 32 := 4224 + 8 * mv
  let o_off : BitVec 32 := 4224 + 29 * mv
  let o_mt : BitVec 32 := 4224 + 33 * mv
  let o_ax : BitVec 32 := 4224 + 37 * mv
  let o_res : BitVec 32 := 4224 + 43 * mv
  let o_ar : BitVec 32 := 4224 + 47 * mv
  Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p_92 =>
    Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                args := (Arg.var p_92.fst, Arg.var nkl, ()) } fun p_93 =>
    Expr.jnz (Arg.var p_93.fst)
      (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                   args := (Arg.var o_ar, Arg.var alen, ()) } fun p =>
       scrOffPtr pScr (Arg.var p.fst) (Arg.var p_92.fst) fun pa =>
       scrOffPtr pScr (Arg.var o_kl) (Arg.var p_92.fst) fun pk =>
       Expr.load i32 (Arg.var pk.fst) fun ld =>
       Expr.store (Arg.var ld) (Arg.var pa.fst)
         (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var p_92.fst, Arg.imm 1, ()) } fun p =>
          Expr.jump Js.fst (Arg.var p.fst, ())))
      (Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p_94 =>
        Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                    args := (Arg.var p_94.fst, Arg.var nres, ()) } fun p_95 =>
        Expr.jnz (Arg.var p_95.fst)
          (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                       args := (Arg.var o_ar, Arg.var alen, ()) } fun p =>
           Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                       args := (Arg.var p.fst, Arg.var nkl, ()) } fun p =>
           scrOffPtr pScr (Arg.var p.fst) (Arg.var p_94.fst) fun pa =>
           scrOffPtr pScr (Arg.var o_res) (Arg.var p_94.fst) fun pr =>
           Expr.load i32 (Arg.var pr.fst) fun ld =>
           Expr.store (Arg.var ld) (Arg.var pa.fst)
             (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var p_94.fst, Arg.imm 1, ()) } fun p =>
              Expr.jump Js.fst (Arg.var p.fst, ())))
          (scrIdxPtr pScr (Arg.imm 4206) fun p_98 =>
           Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                       args := (Arg.var alen, Arg.var nkl, ()) } fun p_99 =>
           Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                       args := (Arg.var p_99.fst, Arg.var nres, ()) } fun p_100 =>
           Expr.store (Arg.var p_100.fst) (Arg.var p_98.fst)
             (scrOffPtr pScr (Arg.var o_off) (Arg.var nc) fun p_104 =>
              Expr.store (t := i32) (Arg.var alen) (Arg.var p_104.fst)
                (scrOffPtr pScr (Arg.var o_mt) (Arg.var nc) fun p_108 =>
                 Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                             args := (Arg.var nkl, Arg.imm 1073741824, ()) } fun p_109 =>
                 Expr.store (Arg.var p_109.fst) (Arg.var p_108.fst)
                   (scrOffPtr pScr (Arg.var o_ax) (Arg.var nc) fun p_113 =>
                    Expr.store (t := i32) (Arg.var nres) (Arg.var p_113.fst)
                      (scrIdxPtr pScr (Arg.imm 4193) fun p_116 =>
                       Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                   args := (Arg.var nc, Arg.imm 1, ()) } fun p_117 =>
                       Expr.store (Arg.var p_117.fst) (Arg.var p_116.fst)
                         (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                            Expr.call (as := [i64, i32]) (bs := []) "kissat_def_kitten_backtrack"
                              (Arg.var cHdr, Arg.var jlvl, PUnit.unit) fun _ =>
                            Expr.call (as := [i64, i32, i32]) (bs := []) "kissat_def_kitten_assign"
                              (Arg.var cHdr, Arg.var uip, Arg.var nc, PUnit.unit) fun _ =>
                            Expr.ret (rs := [Ty.bool]) (Arg.imm true, ())) Blocks.nil) fun Js =>
                          Expr.let_ { sig := [i32, i32],
                                      code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                                      args := (Arg.var nkl, Arg.imm 1, ()) } fun p_118 =>
                          Expr.jnz (Arg.var p_118.fst)
                            (Expr.let_ { sig := [i32, i32], code := OpCode.mul i32,
                                         args := (Arg.imm 41, Arg.var mv, ()) } fun p =>
                             Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                         args := (Arg.imm 4224, Arg.var p.fst, ()) } fun p =>
                             scrIdxPtr pScr (Arg.imm 4211) fun p_121 =>
                             Expr.load i32 (Arg.var p_121.fst) fun ld_11 =>
                             Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
                               Expr.jump Js.fst ()) Blocks.nil) fun Js2 =>
                             Expr.let_ { sig := [i32, i32],
                                         code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                                         args := (Arg.var ld_11, Arg.var o_mv2, ()) } fun p_122 =>
                             Expr.jnz (Arg.var p_122.fst)
                               (scrOffPtr pScr (Arg.var p.fst) (Arg.var ld_11) fun pa =>
                                Expr.store (t := i32) (Arg.var nc) (Arg.var pa.fst)
                                  (scrIdxPtr pScr (Arg.imm 4211) fun pb =>
                                   Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                               args := (Arg.var ld_11, Arg.imm 1, ()) } fun p_123 =>
                                   Expr.store (Arg.var p_123.fst) (Arg.var pb.fst)
                                     (Expr.jump Js2.fst ())))
                               (Expr.jump Js2.fst ()))
                            (scrIdxPtr pScr (Arg.var o_kl) fun p_121 =>
                             Expr.load i32 (Arg.var p_121.fst) fun ld_11 =>
                             scrOffPtr pScr (Arg.var o_kl) (Arg.imm 1) fun p_125 =>
                             Expr.load i32 (Arg.var p_125.fst) fun ld =>
                             Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [])
                               "kissat_def_kitten_watch"
                               (Arg.var cHdr, Arg.var nc, Arg.var ld_11, Arg.var ld, Arg.var nkl,
                                PUnit.unit) fun _ =>
                             Expr.jump Js.fst ()))))))))
        Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, ())

public theorem fidAna_commit_wp (Γ : Env) (Fr : Fa1Frame) (h : FullHdr) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [Ty.bool]) (X : XPost) (scr0 scr_in : List (BitVec 32))
    (confl_cid nres nkl nc alen uip jlvl : BitVec 32) (m_in : Mem 64)
    (hBt : Γ.Has "kissat_def_kitten_backtrack" (fa1KittenBacktrackSpecWith Fr))
    (hWatch : Γ.Has "kissat_def_kitten_watch" (defKittenWatchSpecWith Fr))
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scr0) (h4214 : 4214 < scr0.length) :
    let mv := scr0[4214]'h4214
    let acap := scr0[4207]'(by have := fidK6BufOk_fit hok; unfold fkhMaxV at *; omega)
    256 ≤ mv.toNat → mv.toNat ≤ 8192 → 4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length →
    scr0.length < 2 ^ 30 → scr0[4193]? = some nc → scr0[4206]? = some alen →
    scr0[4207]? = some acap →
    nc.toNat < 4 * mv.toNat → 1 ≤ nkl.toNat → nkl.toNat ≤ mv.toNat →
    nres.toNat ≤ 2 * mv.toNat → alen.toNat + nkl.toNat + nres.toNat ≤ acap.toNat →
    FidAnaInv scr0 mv.toNat scr_in →
    (AnaPre scr0 confl_cid → AnaReadySem scr0 scr_in uip jlvl nkl nres) →
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in →
    (∀ (ok : Bool) (scrb : List (BitVec 32)) (mb : Mem 64),
      FidK6BufOk scrb → FidAnaPost scr0 mv.toNat scrb → DefK6AnaPost scr0 confl_cid scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → Q (ok, ()) mb) →
    wp Γ Q X (fidAnaCommitExpr h.scratch_buf hp mv nres nkl nc alen uip jlvl) m_in := by
  intro mv acap hmv_lo hmv_hi hlen_scr hcap_lt hnc_eq hal_eq hac_eq hnc_lt hnkl_lo hnkl_hi
    hnres_hi halen_le hkin hsemin hm_in hQret
  have hmv_eq : scr0[4214]?.getD 0#32 = mv := by
    rw [List.getElem?_eq_getElem h4214, Option.getD_some]
  have hmv_in : scr_in[fkhMaxV]?.getD 0#32 = mv := by
    unfold fkhMaxV; rw [hkin.2.2.2.2.2.1 4214 (d_true rfl) (d_true rfl), hmv_eq]
  have hnc_in : scr_in[fkhNc]?.getD 0#32 = nc := by
    unfold fkhNc; rw [hkin.2.1 4193 (d_true rfl), hnc_eq, Option.getD_some]
  have hal_in : scr_in[fkhAlen]?.getD 0#32 = alen := by
    unfold fkhAlen; rw [hkin.2.2.2.1 4206 (d_true rfl) (d_true rfl), hal_eq, Option.getD_some]
  have hac_in : scr_in[fkhAcap]?.getD 0#32 = acap := by
    unfold fkhAcap; rw [hkin.2.2.2.1 4207 (d_true rfl) (d_true rfl), hac_eq, Option.getD_some]
  dsimp only [fidAnaCommitExpr]
  refine wp_loop_group (ts := [i32])
    (fun rem p m => ∃ scra : List (BitVec 32), FidAnaInv scr0 mv.toNat scra ∧
      (∀ idx < 4224 + 47 * mv.toNat + alen.toNat, scra[idx]? = scr_in[idx]?) ∧
      (∀ k < p.1.toNat,
        scra[4224 + 47 * mv.toNat + alen.toNat + k]? = scr_in[4224 + 8 * mv.toNat + k]?) ∧
      p.1.toNat ≤ nkl.toNat ∧ rem = nkl.toNat - p.1.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) m)
    ?_ (fun L1 hL1 => head_wp_jump rfl rfl (hL1 nkl.toNat (0#32, ()) m_in
      ⟨scr_in, hkin, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
        Nat.zero_le _, rfl, hm_in⟩))
  rintro L1 rem ⟨i, ⟨⟩⟩ m hL1 ⟨scra, hka, hpre_a, hcp_a, hi_le, hrem, hma⟩
  subst hrem
  have hla : scra.length = scr0.length := hka.1
  refine scr_jnz_ult (fun hi_lt => ?_) (fun hi_ge => ?_)
  · change i.toNat < nkl.toNat at hi_lt
    have him := Nat.lt_of_lt_of_le hi_lt hnkl_hi
    have hi1 : (i + 1#32).toNat = i.toNat + 1 :=
      scr_bv32_add1 (n_succ_lt_u32 1 (k_mul1 him) hmv_hi rfl)
    have hai : alen.toNat + i.toNat < acap.toNat :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _)
        (Nat.le_trans (Nat.le_add_right _ _) halen_le)
    have har_lt : 4224 + 47 * mv.toNat + alen.toNat + i.toNat < scr0.length :=
      k_ar2_lt_len hai hlen_scr
    have h8_lt : 4224 + 8 * mv.toNat + i.toNat < scr0.length :=
      k_reg_lt_len 8 1 (k_mul1 him) hlen_scr rfl
    refine scr_add2_ptr_wp (n := 4224 + 47 * mv.toNat + alen.toNat + i.toNat)
      (scr_off_k_add2 47 (mv := mv) (a := alen) (b := i) (n_lt_u32 har_lt hcap_lt)) ?_
    refine scr_off_load_wp (n := 4224 + 8 * mv.toNat + i.toNat)
      (scr_off_k_add_lt 8 h8_lt hcap_lt) (hla.symm ▸ h8_lt) hma ?_
    refine scr_store_at_wp (n := 4224 + 47 * mv.toNat + alen.toNat + i.toNat)
      (hla.symm ▸ har_lt) hma fun ma' hma' => ?_
    refine head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
    refine hL1 (nkl.toNat - (i + 1#32).toNat) (i + 1#32, ()) ma' (hi1 ▸ n_sub_succ_lt hi_lt)
      ⟨_, fidAnaInv_eq_set rfl (Or.inr (Or.inr (Or.inr (Or.inr
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))) hka,
        fun idx hlt => by
          rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)))]
          exact hpre_a idx hlt,
        fun k hk => ?_, hi1 ▸ Nat.succ_le_of_lt hi_lt, rfl, hma'⟩
    rw [hi1] at hk
    by_cases hki : k < i.toNat
    · rw [List.getElem?_set_ne (k_reg_same_ne (Nat.ne_of_gt hki))]; exact hcp_a k hki
    · have hkeq : k = i.toNat := n_eq_of_lt_succ hk hki; subst hkeq
      rw [List.getElem?_set_self (hla.symm ▸ har_lt),
        ← hpre_a _ (k_reg_lt_reg 8 1 47 (k_mul1 him) rfl),
        List.getElem?_eq_getElem (hla.symm ▸ h8_lt)]
  · change nkl.toNat ≤ i.toNat at hi_ge
    have hi_eq : i.toNat = nkl.toNat := Nat.le_antisymm hi_le hi_ge
    rw [hi_eq] at hcp_a
    refine wp_loop_group (ts := [i32])
      (fun rem p mb => ∃ scrb : List (BitVec 32), FidAnaInv scr0 mv.toNat scrb ∧
        (∀ idx < 4224 + 47 * mv.toNat + alen.toNat, scrb[idx]? = scr_in[idx]?) ∧
        (∀ k < nkl.toNat,
          scrb[4224 + 47 * mv.toNat + alen.toNat + k]? = scr_in[4224 + 8 * mv.toNat + k]?) ∧
        (∀ r < p.1.toNat,
          scrb[4224 + 47 * mv.toNat + alen.toNat + nkl.toNat + r]? =
            scr_in[4224 + 43 * mv.toNat + r]?) ∧
        p.1.toNat ≤ nres.toNat ∧ rem = nres.toNat - p.1.toNat ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb)
      ?_ (fun L2 hL2 => head_wp_jump rfl rfl (hL2 nres.toNat (0#32, ()) m
        ⟨scra, hka, hpre_a, hcp_a, fun _ h => absurd h (Nat.not_lt_zero _),
          Nat.zero_le _, rfl, hma⟩))
    rintro L2 rem2 ⟨j, ⟨⟩⟩ mb hL2 ⟨scrb, hkb, hpre_b, hkl_b, hres_b, hj_le, hrem2, hmb⟩
    subst hrem2
    have hlb : scrb.length = scr0.length := hkb.1
    refine scr_jnz_ult (fun hj_lt => ?_) (fun hj_ge => ?_)
    · change j.toNat < nres.toNat at hj_lt
      have hj2 := Nat.lt_of_lt_of_le hj_lt hnres_hi
      have hj1 : (j + 1#32).toNat = j.toNat + 1 :=
        scr_bv32_add1 (n_succ_lt_u32 2 hj2 hmv_hi rfl)
      have haj : alen.toNat + nkl.toNat + j.toNat < acap.toNat :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_lt _) halen_le
      have har_lt : 4224 + 47 * mv.toNat + alen.toNat + nkl.toNat + j.toNat < scr0.length :=
        k_ar3_lt_len haj hlen_scr
      have h43_lt : 4224 + 43 * mv.toNat + j.toNat < scr0.length :=
        k_reg_lt_len 43 2 hj2 hlen_scr rfl
      refine head_wp_add rfl rfl <|
        scr_add2_ptr_wp (n := 4224 + 47 * mv.toNat + alen.toNat + nkl.toNat + j.toNat)
          (scr_off_k_add3 47 (mv := mv) (a := alen) (b := nkl) (c := j)
            (n_lt_u32 har_lt hcap_lt)) ?_
      refine scr_off_load_wp (n := 4224 + 43 * mv.toNat + j.toNat)
        (scr_off_k_add_lt 43 h43_lt hcap_lt) (hlb.symm ▸ h43_lt) hmb ?_
      refine scr_store_at_wp (n := 4224 + 47 * mv.toNat + alen.toNat + nkl.toNat + j.toNat)
        (hlb.symm ▸ har_lt) hmb fun mb' hmb' => ?_
      refine head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
      refine hL2 (nres.toNat - (j + 1#32).toNat) (j + 1#32, ()) mb' (hj1 ▸ n_sub_succ_lt hj_lt)
        ⟨_, fidAnaInv_eq_set rfl (Or.inr (Or.inr (Or.inr (Or.inr (Nat.le_trans
            (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
              (Nat.le_add_right _ _))))))) hkb,
          fun idx hlt => by
            rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt
              (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))]
            exact hpre_b idx hlt,
          fun k hk => by
            rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _)
              (Nat.le_add_right _ _)))]
            exact hkl_b k hk,
          fun r hr => ?_, hj1 ▸ Nat.succ_le_of_lt hj_lt, rfl, hmb'⟩
      rw [hj1] at hr
      by_cases hrj : r < j.toNat
      · rw [List.getElem?_set_ne (k_reg_same_ne (Nat.ne_of_gt hrj))]; exact hres_b r hrj
      · have hreq : r = j.toNat := n_eq_of_lt_succ hr hrj; subst hreq
        rw [List.getElem?_set_self (hlb.symm ▸ har_lt),
          ← hpre_b _ (k_reg_lt_reg 43 2 47 hj2 rfl),
          List.getElem?_eq_getElem (hlb.symm ▸ h43_lt)]
    · change nres.toNat ≤ j.toNat at hj_ge
      have hj_eq : j.toNat = nres.toNat := Nat.le_antisymm hj_le hj_ge
      rw [hj_eq] at hres_b
      have h29_lt := k_reg_lt_len 29 4 hnc_lt hlen_scr rfl
      have h33_lt := k_reg_lt_len 33 4 hnc_lt hlen_scr rfl
      have h37_lt := k_reg_lt_len 37 4 hnc_lt hlen_scr rfl
      refine scr_imm_ptr_wp (n := 4206) rfl <|
        head_wp_add rfl rfl <| head_wp_add rfl rfl <|
        scr_store_at_wp (n := 4206) (hlb.symm ▸ k_hdr_lt hlen_scr rfl) hmb fun m1 hm1 =>
        scr_off_store_wp (n := 4224 + 29 * mv.toNat + nc.toNat)
          (scr_off_k_add_lt 29 h29_lt hcap_lt)
          (by rw [List.length_set, hlb]; exact h29_lt) hm1 fun m2 hm2 =>
        head_wp_add rfl rfl <|
        scr_ptr_wp (n := 4224 + 33 * mv.toNat + nc.toNat)
          (scr_off_k_add_lt 33 h33_lt hcap_lt) <|
        head_wp_or rfl rfl <|
        scr_store_at_wp (n := 4224 + 33 * mv.toNat + nc.toNat)
          (by rw [List.length_set, List.length_set, hlb]; exact h33_lt) hm2 fun m3 hm3 =>
        scr_off_store_wp (n := 4224 + 37 * mv.toNat + nc.toNat)
          (scr_off_k_add_lt 37 h37_lt hcap_lt)
          (by rw [List.length_set, List.length_set, List.length_set, hlb]; exact h37_lt)
          hm3 fun m4 hm4 =>
        scr_imm_ptr_wp (n := 4193) rfl <|
        head_wp_add rfl rfl <|
        scr_store_at_wp (n := 4193)
          (by rw [List.length_set, List.length_set, List.length_set, List.length_set, hlb]
              exact k_hdr_lt hlen_scr rfl)
          hm4 fun m5 hm5 => ?_
      let scrc := ((((scrb.set 4206 ((alen + nkl) + nres)).set
        (4224 + 29 * mv.toNat + nc.toNat) alen).set
        (4224 + 33 * mv.toNat + nc.toNat) (nkl ||| 1073741824#32)).set
        (4224 + 37 * mv.toNat + nc.toNat) nres).set 4193 (nc + 1#32)
      have hfin := fidAnaCommit_fin hok hkb h4214 hmv_eq hmv_lo hmv_hi hnc_eq hac_eq
        hnc_lt hnkl_hi halen_le
      have hscrc_len : scrc.length = scr0.length := hfin.1.1
      have hnc_gt : nc.toNat < (scrc[fkhNc]?.getD 0#32).toNat := by
        dsimp only [scrc, fkhNc]
        rw [List.getElem?_set_self (by
          rw [List.length_set, List.length_set, List.length_set, List.length_set, hlb]
          exact k_hdr_lt hlen_scr rfl), Option.getD_some,
          scr_bv32_add1 (n_succ_lt_u32 4 hnc_lt hmv_hi rfl)]
        exact Nat.lt_succ_self _
      have hmv_c : scrc[fkhMaxV]?.getD 0#32 = mv := by
        unfold fkhMaxV; rw [hfin.1.2.2.2.2.2.2.2.2.2.1, hmv_eq]
      have hcm := fun hpre0 => dk6_inv_of_ana_commit hmv_in hnc_in hal_in hac_in hmv_hi hnc_lt
        hnkl_hi halen_le (hsemin hpre0) (hlb.trans hkin.1.symm) hpre_b hkl_b hres_b
      let invAfter : Mem 64 → Prop := fun md => ∃ scrd : List (BitVec 32),
        FidAnaPost scr0 mv.toNat scrd ∧ FidK6BufOk scrd ∧
        (AnaPre scr0 confl_cid →
          DefK6Inv scrd ∧ DefK6OrigPres scr0 scrd ∧
          nc.toNat < (scrd[fkhNc]?.getD 0#32).toNat ∧
          dk6Sz scrd nc.toNat = nkl.toNat ∧
          (∀ k < nkl.toNat, dk6Lit scrd nc.toNat k =
            (scr_in[4224 + 8 * mv.toNat + k]?.getD 0#32).toNat) ∧
          (∀ idx < 4224 + 11 * mv.toNat, idx ≠ fkhNc → idx ≠ fkhAlen → idx ≠ fkhNunits →
            scrd[idx]? = scr_in[idx]?)) ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrd ⋆ R) md
      refine wp_join0 invAfter (fun _ md hmd => ?_) (fun J hJ => ?_)
      · rcases hmd with ⟨scrd, hpd, hokd, hsemd, hmd⟩
        refine fidAna_call_backtrack hBt hFr hokd hmv_eq hmd hpd
          (fun scre me hpe hoke hfr_bt hbt_sem hme => ?_)
        refine fidAna_call_assign hAssign hFr hoke hmv_eq hme hpe
          (fun scrf mf hpf hokf hfr_as hsem_as hmf => head_wp_ret rfl ?_)
        refine hQret true scrf mf hokf hpf (fun hinv0 hlvl0 hcid0 hcf0 => ?_) hmf
        have hpre0 : AnaPre scr0 confl_cid := ⟨hinv0, hlvl0, hcid0, hcf0⟩
        have hready := hsemin hpre0
        obtain ⟨hinvd, horigd, hnc_d, hsz_d, hlit_d, hidx_d⟩ := hsemd hpre0
        have hmv_d : scrd[fkhMaxV]?.getD 0#32 = mv := by
          unfold fkhMaxV; rw [hpd.2.2.2.2.2.2.2.2.2.1, hmv_eq]
        have hidx_hdr : ∀ i, decide (i < 4224 ∧ i ≠ fkhNc ∧ i ≠ fkhAlen ∧ i ≠ fkhNunits) = true →
            scrd[i]?.getD 0#32 = scr_in[i]?.getD 0#32 := fun i hi => by
          have p := d_true hi; rw [hidx_d i (k_hdr_lt_kbase p.1) p.2.1 p.2.2.1 p.2.2.2]
        have hnv_d := hidx_hdr fkhNv rfl
        have hlvl_d := hidx_hdr fkhLvl rfl
        have hte_d := hidx_hdr fkhTrlEnd rfl
        have hlv_eq : ∀ v < mv.toNat, scrd[4224 + v]?.getD 0#32 = scr_in[4224 + v]?.getD 0#32 :=
          fun v hv => by rw [hidx_d (4224 + v) (k_reg0_lt_base 11 hv rfl) (k_hdr_ne_base rfl)
            (k_hdr_ne_base rfl) (k_hdr_ne_base rfl)]
        have htrl_eq : ∀ i < mv.toNat,
            scrd[4224 + 5 * mv.toNat + i]?.getD 0#32 = scr_in[4224 + 5 * mv.toNat + i]?.getD 0#32 :=
          fun i hi => by rw [hidx_d (4224 + 5 * mv.toNat + i)
            (k_reg_lt_base 5 1 11 (k_mul1 hi) rfl) (k_hdr_ne_add rfl) (k_hdr_ne_add rfl)
            (k_hdr_ne_add rfl)]
        have hnv_le : (scr_in[fkhNv]?.getD 0#32).toNat ≤ mv.toNat := by
          have := hready.1.2.1.1; rwa [hmv_in] at this
        have hte_le := Nat.le_trans hready.1.2.2.2.2.1.1 hnv_le
        obtain ⟨hpre_as, horige, _⟩ := dk6_assign_pre_after_bt (uip := uip) hoke hmv_d hnc_d hinvd
          horigd (hnv_d.symm ▸ hready.2.2.1) (hlvl_d.symm ▸ hready.2.2.2.1)
          (by rw [hlvl_d, hlv_eq _ (Nat.lt_of_lt_of_le (n_div2_lt hready.2.2.1) hnv_le)]
              exact hready.2.2.2.2.1)
          (by rcases hready.2.2.2.2.2.1 with rfl | ⟨ti, hti, htl⟩
              · exact Or.inl rfl
              · refine Or.inr ⟨ti, hte_d.symm ▸ hti, ?_⟩
                have htl_lt := (hready.1.2.2.2.2.1.2.2.2.2.2.1 ti hti).1; rw [hmv_in] at htl_lt
                rw [htrl_eq ti (Nat.lt_of_lt_of_le hti hte_le),
                  hlv_eq _ (Nat.lt_of_lt_of_le (n_div2_lt htl_lt) hnv_le)]
                simpa only [hmv_in] using htl)
          hnkl_lo hsz_d
          (by rw [hlit_d 0 hnkl_lo, Nat.add_zero]
              have h0 := hready.2.2.2.2.2.2.1; rw [hmv_in] at h0; rw [h0])
          (fun k hk1 hk2 => by
            rw [hlit_d k hk2]
            have hkl_k := hready.2.2.2.2.2.2.2.1 k hk2
            obtain ⟨hlvl_k, j, hj, htrl_j⟩ := hready.2.2.2.2.2.2.2.2.1 k hk1 hk2
            rw [hmv_in] at hkl_k hlvl_k htrl_j
            exact ⟨by rw [hlv_eq _ (Nat.lt_of_lt_of_le (n_div2_lt hkl_k) hnv_le)]; exact hlvl_k,
              j, hte_d.symm ▸ hj,
              by rw [htrl_eq j (Nat.lt_of_lt_of_le hj hte_le)]; exact htrl_j⟩)
          hfr_bt hbt_sem
        exact ⟨hsem_as hpre_as, dk6_origPres_trans horige (dk6_origPres_of_assign hpre_as.1 hfr_as)⟩
      · refine scr_jnz_eq_imm (fun hnkl1 => ?_) (fun hnkl_ne => ?_)
        · have hnkl1' : nkl.toNat = 1 := congrArg BitVec.toNat hnkl1
          refine head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
            scr_imm_load_wp (n := 4211) rfl (hscrc_len.symm ▸ k_hdr_lt hlen_scr rfl) hm5 ?_
          let nu := scrc[4211]'(hscrc_len.symm ▸ k_hdr_lt hlen_scr rfl)
          refine wp_join0 invAfter (fun _ m' hm' => head_wp_jump rfl rfl (hJ m' hm'))
            (fun J2 hJ2 => ?_)
          refine scr_jnz_ult (fun hnu_lt => ?_) (fun hnu_ge => ?_)
          · change nu.toNat < (mv <<< (1 : Nat)).toNat at hnu_lt
            rw [scr_bv32_shl1_nat (Nat.lt_of_le_of_lt (n_mul2_le hmv_hi) (d_true rfl))] at hnu_lt
            have h41_lt := k_reg_lt_len 41 2 hnu_lt hlen_scr rfl
            refine scr_off_store_wp (n := 4224 + 41 * mv.toNat + nu.toNat)
              (scr_off_k_add_lt 41 h41_lt hcap_lt) (hscrc_len.symm ▸ h41_lt) hm5 fun m6 hm6 =>
              scr_imm_ptr_wp (n := 4211) rfl <|
              head_wp_add rfl rfl <|
              scr_store_at_wp (n := 4211)
                (by rw [List.length_set]; exact hscrc_len.symm ▸ k_hdr_lt hlen_scr rfl)
                hm6 fun m7 hm7 => head_wp_jump rfl rfl (hJ2 m7 ?_)
            have hup := fidAnaPost_of_unit_push (nc := nc) (nu1 := nu + 1#32) (nu := nu.toNat)
              hfin.1 hfin.2 (by rw [hmv_c])
            refine ⟨_, hup.1, hup.2, fun hpre0 => ?_, hm7⟩
            obtain ⟨hcl_c, hu_c, ⟨chs, hw_c, _, _⟩, htr_c, hfl_c, horig_c, hsz_c, hlit_c, hidx_c⟩ :=
              hcm hpre0
            have hnu_gd : scrc[fkhNunits]?.getD 0#32 = nu := by
              dsimp only [fkhNunits, nu]; rw [List.getElem?_eq_getElem, Option.getD_some]
            obtain ⟨hinv_d, horig_d, hsz_d, hlit_d, hidx_d⟩ := dk6_inv_of_ana_unit_push hfin.2 hmv_c
              hnc_gt hnu_gd hnu_lt (by rw [hsz_c, hnkl1'])
              ⟨hfin.2, hcl_c, hu_c, ⟨chs, hw_c⟩, htr_c, hfl_c⟩ horig_c
            exact ⟨hinv_d, horig_d,
              by rw [hidx_d fkhNc (k_hdr_lt_kbase (d_true rfl)) (d_true rfl)]; exact hnc_gt,
              by rw [hsz_d, hnkl1'],
              fun k hk => by
                rw [hnkl1'] at hk
                have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
                subst hk0; rw [hlit_d, hlit_c 0 hnkl_lo],
              fun idx hlt h1 h2 h3 =>
                have hlt29 := Nat.lt_of_lt_of_le hlt (k_base_le_base 11 29 rfl)
                (hidx_d idx hlt29 h3).trans (hidx_c idx hlt29 h1 h2)⟩
          · refine head_wp_jump rfl rfl (hJ2 m5 ⟨scrc, hfin.1, hfin.2, fun hpre0 => ?_, hm5⟩)
            obtain ⟨hcl_c, hu_c, ⟨chs, hw_c, _, _⟩, htr_c, hfl_c, horig_c, hsz_c, hlit_c, hidx_c⟩ :=
              hcm hpre0
            exact ⟨⟨hfin.2, hcl_c, hu_c, ⟨chs, hw_c⟩, htr_c, hfl_c⟩, horig_c, hnc_gt, hsz_c,
              hlit_c, fun idx hlt h1 h2 _ =>
                hidx_c idx (Nat.lt_of_lt_of_le hlt (k_base_le_base 11 29 rfl)) h1 h2⟩
        · have hnkl_ge2 : 2 ≤ nkl.toNat :=
            Nat.lt_of_le_of_ne hnkl_lo (fun h1 => hnkl_ne (BitVec.eq_of_toNat_eq h1.symm))
          have h0_mv : 0 < mv.toNat := Nat.lt_of_lt_of_le (d_true rfl) hmv_lo
          have h1_mv : 1 < mv.toNat := Nat.lt_of_lt_of_le (d_true rfl) hmv_lo
          have h8_0 := k_reg_lt_len 8 1 (k_mul1 h0_mv) hlen_scr rfl
          have h8_1 := k_reg_lt_len 8 1 (k_mul1 h1_mv) hlen_scr rfl
          have h8_0' : 4224 + 8 * mv.toNat < scr0.length := Nat.add_zero _ ▸ h8_0
          have ho8 : (4224#32 + 8#32 * mv).toNat = 4224 + 8 * mv.toNat := by
            simpa using scr_off_k_add_lt 8 (mv := mv) (x := 0#32) h8_0 hcap_lt
          refine scr_ptr_wp (n := 4224 + 8 * mv.toNat) ho8 <|
            scr_load_at_wp (n := 4224 + 8 * mv.toNat) (hscrc_len.symm ▸ h8_0') hm5 <|
            head_wp_add rfl rfl <|
            scr_ptr_wp (n := 4224 + 8 * mv.toNat + 1)
              (scr_off_k_add_lt 8 (mv := mv) (x := 1#32) h8_1 hcap_lt) <|
            scr_load_at_wp (n := 4224 + 8 * mv.toNat + 1) (hscrc_len.symm ▸ h8_1) hm5 ?_
          refine fidAna_call_watch hWatch hFr hfin.2 hmv_eq hm5 hfin.1
            (fun scrd md hpd hokd hfr_w hwp_w hmd => head_wp_jump rfl rfl (hJ md ?_))
          refine ⟨scrd, hpd, hokd, fun hpre0 => ?_, hmd⟩
          have hready := hsemin hpre0
          obtain ⟨hcl_c, hu_c, hch_c, htr_c, hfl_c, horig_c, hsz_c, hlit_c, hidx_c⟩ := hcm hpre0
          have hnv_c : scrc[fkhNv]?.getD 0#32 = scr_in[fkhNv]?.getD 0#32 := by
            rw [hidx_c fkhNv (k_hdr_lt_kbase (d_true rfl)) (d_true rfl) (d_true rfl)]
          have hl0_eq : (scrc[4224 + 8 * mv.toNat]'(hscrc_len.symm ▸ h8_0')).toNat =
              dk6Lit scrc nc.toNat 0 := by
            have hlt29 : 4224 + 8 * mv.toNat < 4224 + 29 * mv.toNat :=
              Nat.add_zero _ ▸ k_reg_lt_base 8 1 29 (k_mul1 h0_mv) rfl
            rw [hlit_c 0 hnkl_lo, Nat.add_zero,
              ← hidx_c (4224 + 8 * mv.toNat) hlt29 (k_hdr_ne_base rfl) (k_hdr_ne_base rfl),
              List.getElem?_eq_getElem (hscrc_len.symm ▸ h8_0'), Option.getD_some]
          have hl1_eq : (scrc[4224 + 8 * mv.toNat + 1]'(hscrc_len.symm ▸ h8_1)).toNat =
              dk6Lit scrc nc.toNat 1 := by
            rw [hlit_c 1 hnkl_ge2,
              ← hidx_c (4224 + 8 * mv.toNat + 1) (k_reg_lt_base 8 1 29 (k_mul1 h1_mv) rfl)
                (k_hdr_ne_add rfl) (k_hdr_ne_add rfl),
              List.getElem?_eq_getElem (hscrc_len.symm ▸ h8_1), Option.getD_some]
          obtain ⟨hinv_d, horig_d, hsz_d, hlit_d, hidx_d⟩ := dk6_inv_of_ana_watch hokd hmv_c hnc_gt
            hl0_eq hl1_eq
            (by rw [hl0_eq, hlit_c 0 hnkl_lo, hnv_c]
                have := hready.2.2.2.2.2.2.2.1 0 hnkl_lo; rwa [hmv_in] at this)
            (by rw [hl1_eq, hlit_c 1 hnkl_ge2, hnv_c]
                have := hready.2.2.2.2.2.2.2.1 1 hnkl_ge2; rwa [hmv_in] at this)
            hsz_c hnkl_ge2 hcl_c hu_c htr_c hfl_c horig_c hch_c hfr_w hwp_w
            (hscrc_len.symm ▸ Nat.le_trans (Nat.le_add_right _ _) hlen_scr)
            (by rw [hscrc_len, hidx_c fkhAcap (k_hdr_lt_kbase (d_true rfl))
                  (d_true rfl) (d_true rfl), hac_in]
                exact hlen_scr)
          exact ⟨hinv_d, horig_d,
            by rw [hidx_d fkhNc (k_hdr_lt_kbase (d_true rfl))]; exact hnc_gt,
            hsz_d, fun k hk => (hlit_d k hk).trans (hlit_c k hk),
            fun idx hlt h1 h2 _ =>
              (hidx_d idx hlt).trans
                (hidx_c idx (Nat.lt_of_lt_of_le hlt (k_base_le_base 11 29 rfl)) h1 h2)⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition
