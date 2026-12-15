/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition
public import LeanQbe.T.Examples.Kissat.Src.Definition
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1PropHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1AnalyzeHelpers
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1AnalyzePost
import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Proof of `kissat_def_kitten_analyze` (`Proofs.Definition.kissat_def_kitten_analyze`)

Provides both:
- `kissat_def_kitten_analyze_wp_framed` over any `Fr : Fa1Frame`
- `kissat_def_kitten_analyze_wp` against `defKittenAnalyzeSpec`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Ref

/-! ## 0. Pure `Nat` & Frame-Preservation Micro-Kit -/

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem n_ne_gt_d {a b c : Nat} (h : b ≤ c) (hd : decide (a < b) = true) : c ≠ a :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le (d_true hd) h)
private theorem n_div2_lt {l n : Nat} (h : l < 2 * n) : l / 2 < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm 2 n ▸ h)
private theorem k_mul1 {a b : Nat} (h : a < b) : a < 1 * b := (Nat.one_mul b).symm ▸ h
private theorem k_rge (k1 k2 : Nat) {mv x : Nat} (hk : decide (k1 ≤ k2) = true) :
    4224 + k1 * mv ≤ 4224 + k2 * mv + x :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right mv (d_true hk)) _) (Nat.le_add_right _ _)
private theorem k_rlt (k1 c1 k2 : Nat) {mv x : Nat} (hx : x < c1 * mv)
    (hk : decide (k1 + c1 ≤ k2) = true) : 4224 + k1 * mv + x < 4224 + k2 * mv := by
  have h1 : (k1 + c1) * mv ≤ k2 * mv := Nat.mul_le_mul_right mv (d_true hk)
  rw [Nat.add_mul] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _)
    (Nat.add_assoc 4224 (k1 * mv) (c1 * mv) ▸ Nat.add_le_add_left h1 4224)
private theorem k_rlen (k c : Nat) {mv x len : Nat} (hx : x < c * mv)
    (hb : 4224 + 47 * mv ≤ len) (hk : decide (k + c ≤ 47) = true) :
    4224 + k * mv + x < len := Nat.lt_of_lt_of_le (k_rlt k c 47 hx hk) hb
private theorem k_r0_lt (k2 : Nat) {mv x : Nat} (hx : x < mv) (hk : decide (1 ≤ k2) = true) :
    4224 + x < 4224 + k2 * mv := by
  have h := k_rlt 0 1 k2 (k_mul1 hx) hk; rwa [Nat.zero_mul, Nat.add_zero] at h
private theorem k_r1_lt (k2 : Nat) {mv x : Nat} (hx : x < mv) (hk : decide (2 ≤ k2) = true) :
    4224 + mv + x < 4224 + k2 * mv := by
  have h := k_rlt 1 1 k2 (k_mul1 hx) hk; rwa [Nat.one_mul] at h
private theorem dk6_off_add_lt {scr : List (BitVec 32)} {cid off k : Nat}
    (hend : dk6End scr cid ≤ off) (hk : k < dk6Sz scr cid) : dk6Off scr cid + k < off := by
  unfold dk6End at hend; split at hend
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.le_trans (Nat.le_add_right _ _) hend)
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hend
private theorem fr_hdr {scra scrb : List (BitVec 32)} {mv acap i : Nat}
    (hfit : 4224 + 47 * mv + acap ≤ scra.length)
    (hfr : ∀ idx < scra.length, idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
      (idx < 4224 + 6 * mv ∨ 4224 + 9 * mv ≤ idx) →
      (idx < 4224 + 43 * mv ∨ 4224 + 45 * mv ≤ idx) → scrb[idx]? = scra[idx]?)
    (hi : decide (i < 4224 ∧ i ≠ 4208 ∧ i ≠ 4209 ∧ i ≠ 4210 ∧ i ≠ 4212) = true) :
    scrb[i]? = scra[i]? := by
  have h := d_true hi
  exact hfr i (Nat.lt_of_lt_of_le h.1 (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) hfit)))
    h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 (Or.inl (Nat.lt_of_lt_of_le h.1 (Nat.le_add_right _ _)))
    (Or.inl (Nat.lt_of_lt_of_le h.1 (Nat.le_add_right _ _)))
private theorem fr_reg (k c : Nat) {scra scrb : List (BitVec 32)} {mv acap x : Nat}
    (hfit : 4224 + 47 * mv + acap ≤ scra.length)
    (hfr : ∀ idx < scra.length, idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
      (idx < 4224 + 6 * mv ∨ 4224 + 9 * mv ≤ idx) →
      (idx < 4224 + 43 * mv ∨ 4224 + 45 * mv ≤ idx) → scrb[idx]? = scra[idx]?)
    (hx : x < c * mv) (h47 : decide (k + c ≤ 47) = true)
    (h69 : decide (k + c ≤ 6 ∨ 9 ≤ k) = true) (h43 : decide (k + c ≤ 43 ∨ 45 ≤ k) = true) :
    scrb[4224 + k * mv + x]? = scra[4224 + k * mv + x]? :=
  hfr _ (k_rlen k c hx (Nat.le_trans (Nat.le_add_right _ _) hfit) h47)
    (n_ne_gt_d scr_ge4224 rfl) (n_ne_gt_d scr_ge4224 rfl)
    (n_ne_gt_d scr_ge4224 rfl) (n_ne_gt_d scr_ge4224 rfl)
    ((d_true h69).imp (fun h => k_rlt k c 6 hx (decide_eq_true h))
      (fun h => k_rge 9 k (decide_eq_true h)))
    ((d_true h43).imp (fun h => k_rlt k c 43 hx (decide_eq_true h))
      (fun h => k_rge 45 k (decide_eq_true h)))
private theorem fr_ar {scra scrb : List (BitVec 32)} {mv acap off k : Nat}
    (hfit : 4224 + 47 * mv + acap ≤ scra.length)
    (hfr : ∀ idx < scra.length, idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
      (idx < 4224 + 6 * mv ∨ 4224 + 9 * mv ≤ idx) →
      (idx < 4224 + 43 * mv ∨ 4224 + 45 * mv ≤ idx) → scrb[idx]? = scra[idx]?)
    (hlt : off + k < acap) :
    scrb[4224 + 47 * mv + off + k]? = scra[4224 + 47 * mv + off + k]? :=
  hfr _ (Nat.add_assoc (4224 + 47 * mv) off k ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt _) hfit)
    (n_ne_gt_d scr_ge4224_2 rfl) (n_ne_gt_d scr_ge4224_2 rfl)
    (n_ne_gt_d scr_ge4224_2 rfl) (n_ne_gt_d scr_ge4224_2 rfl)
    (Or.inr (Nat.le_trans (k_rge 9 47 rfl) (Nat.le_add_right _ _)))
    (Or.inr (Nat.le_trans (k_rge 45 47 rfl) (Nat.le_add_right _ _)))
private theorem n_xor1_mod2 (l : Nat) : (l ^^^ 1) % 2 = 1 - l % 2 := by
  rw [fa1_nat_xor1_eq]
  rcases Nat.mod_two_eq_zero_or_one l with h | h <;> rw [h]
  · rw [Nat.mul_zero, Nat.sub_zero, Nat.add_mod, h]
  · have hd := (Nat.div_add_mod l 2).symm; rw [h] at hd
    have hsub : l + 1 - 2 * 1 = 2 * (l / 2) := by
      conv => lhs; rw [hd]
      rw [show 2 * 1 = 2 from rfl, Nat.add_assoc, show 1 + 1 = 2 from rfl, Nat.add_sub_cancel]
    rw [hsub, Nat.mul_mod_right]

/-! ## 1. 1UIP Resolution Semantic Transition Lemmas -/

private theorem ana_origPres_of_ana_cl {scr0 scra scrb : List (BitVec 32)} {mv : Nat}
    (hmv : (scra[fkhMaxV]?.getD 0#32).toNat = mv) (_hmv_lo : 256 ≤ mv)
    (hfit : 4224 + 47 * mv + (scra[fkhAcap]?.getD 0#32).toNat ≤ scra.length)
    (hok : FidK6BufOk scra) (hcl : DefK6ClausesOk scra)
    (horig : DefK6OrigPres scr0 scra)
    (hfr : ∀ idx < scra.length, idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
      (idx < 4224 + 6 * mv ∨ 4224 + 9 * mv ≤ idx) →
      (idx < 4224 + 43 * mv ∨ 4224 + 45 * mv ≤ idx) → scrb[idx]? = scra[idx]?) :
    DefK6OrigPres scr0 scrb := by
  have hnc_le := fidK6BufOk_nc_le hok; rw [hmv] at hnc_le
  have hal_le := fidK6BufOk_alen_le hok
  have hmv_eq : scrb[fkhMaxV]? = scra[fkhMaxV]? := fr_hdr hfit hfr rfl
  have honc_eq : scrb[fkhOrigNc]? = scra[fkhOrigNc]? := fr_hdr hfit hfr rfl
  refine dk6_origPres_trans horig ⟨honc_eq, hmv_eq, fun c hc => ?_⟩
  have hc_nc := Nat.lt_of_lt_of_le hc hcl.2.1
  have hc_4m := Nat.lt_of_lt_of_le hc_nc hnc_le
  have hof := fr_reg 29 4 hfit hfr hc_4m rfl rfl rfl
  have hmt := fr_reg 33 4 hfit hfr hc_4m rfl rfl rfl
  have hax := fr_reg 37 4 hfit hfr hc_4m rfl rfl rfl
  have hsz : dk6Sz scrb c = dk6Sz scra c := by dsimp only [dk6Sz, dk6Meta]; rw [hmv_eq, hmv, hmt]
  refine ⟨by dsimp only [dk6Aux]; rw [hmv_eq, hmv, hax], hsz,
    fun k hk => ⟨k, by rw [hsz]; exact hk, ?_⟩⟩
  have hlt := dk6_off_add_lt (hcl.2.2.1 c hc_nc).1 hk
  dsimp only [dk6Off] at hlt; rw [hmv] at hlt
  dsimp only [dk6Lit, dk6Off]; rw [hmv_eq, hmv, hof, fr_ar hfit hfr (Nat.lt_of_lt_of_le hlt hal_le)]

private theorem ana_sat_of_ana_cl {scra scrb : List (BitVec 32)} {mv c : Nat} {β : Nat → Bool}
    (hmv : (scra[fkhMaxV]?.getD 0#32).toNat = mv) (_hmv_lo : 256 ≤ mv)
    (hfit : 4224 + 47 * mv + (scra[fkhAcap]?.getD 0#32).toNat ≤ scra.length)
    (hok : FidK6BufOk scra) (hcl : DefK6ClausesOk scra)
    (hc : c < (scra[fkhNc]?.getD 0#32).toNat)
    (hfr : ∀ idx < scra.length, idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
      (idx < 4224 + 6 * mv ∨ 4224 + 9 * mv ≤ idx) →
      (idx < 4224 + 43 * mv ∨ 4224 + 45 * mv ≤ idx) → scrb[idx]? = scra[idx]?) :
    dk6Sat β scrb c ↔ dk6Sat β scra c := by
  have hnc_le := fidK6BufOk_nc_le hok; rw [hmv] at hnc_le
  have hal_le := fidK6BufOk_alen_le hok
  have hc_4m := Nat.lt_of_lt_of_le hc hnc_le
  have hmv_eq : scrb[fkhMaxV]? = scra[fkhMaxV]? := fr_hdr hfit hfr rfl
  have hof := fr_reg 29 4 hfit hfr hc_4m rfl rfl rfl
  have hmt := fr_reg 33 4 hfit hfr hc_4m rfl rfl rfl
  have hsz : dk6Sz scrb c = dk6Sz scra c := by dsimp only [dk6Sz, dk6Meta]; rw [hmv_eq, hmv, hmt]
  have hlit : ∀ k < dk6Sz scra c, dk6Lit scrb c k = dk6Lit scra c k := fun k hk => by
    have hlt := dk6_off_add_lt (hcl.2.2.1 c hc).1 hk
    dsimp only [dk6Off] at hlt; rw [hmv] at hlt
    dsimp only [dk6Lit, dk6Off]
    rw [hmv_eq, hmv, hof, fr_ar hfit hfr (Nat.lt_of_lt_of_le hlt hal_le)]
  dsimp only [dk6Sat]
  constructor <;> rintro ⟨k, hk, hev⟩
  · rw [hsz] at hk; exact ⟨k, hk, by rw [← hlit k hk]; exact hev⟩
  · exact ⟨k, by rw [hsz]; exact hk, by rw [hlit k hk]; exact hev⟩

private theorem ana_init_sem {scr0 : List (BitVec 32)} {confl_cid : BitVec 32}
    (hpre : AnaPre scr0 confl_cid) :
    let scr4 := (((scr0.set 4209 1#32).set 4208 0#32).set 4210 0#32).set 4212 0#32
    DefK6AnaInv scr4 (scr0[fkhTrlEnd]?.getD 0#32).toNat ∧ DefK6OrigPres scr0 scr4 := by
  intro scr4
  rcases hpre with ⟨hinv, hlvl, _, _⟩
  have hmin := fidK6BufOk_min_len hinv.1
  have hne : ∀ idx, idx ≠ 4208 → idx ≠ 4209 → idx ≠ 4210 → idx ≠ 4212 →
      scr4[idx]? = scr0[idx]? := fun idx h1 h2 h3 h4 => by
    dsimp only [scr4]
    rw [List.getElem?_set_ne h4.symm, List.getElem?_set_ne h3.symm,
      List.getElem?_set_ne h1.symm, List.getElem?_set_ne h2.symm]
  have hge : ∀ idx, 4224 ≤ idx → scr4[idx]? = scr0[idx]? := fun _ h =>
    hne _ (n_ne_gt_d h rfl) (n_ne_gt_d h rfl) (n_ne_gt_d h rfl) (n_ne_gt_d h rfl)
  have hhd : ∀ i, decide (i ≠ 4208 ∧ i ≠ 4209 ∧ i ≠ 4210 ∧ i ≠ 4212) = true →
      scr4[i]? = scr0[i]? := fun i h =>
    have hd := d_true h; hne i hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
  have hmv := hhd fkhMaxV rfl; have hnv := hhd fkhNv rfl
  have hnc := hhd fkhNc rfl; have honc := hhd fkhOrigNc rfl; have hte4 := hhd fkhTrlEnd rfl
  have hcl_eq : ∀ c < (scr0[fkhNc]?.getD 0#32).toNat,
      scr4[4224 + 29 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr0[4224 + 29 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr4[4224 + 33 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr0[4224 + 33 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr4[4224 + 37 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr0[4224 + 37 * (scr0[fkhMaxV]?.getD 0#32).toNat + c]? := fun _ _ =>
    ⟨hge _ scr_ge4224, hge _ scr_ge4224, hge _ scr_ge4224⟩
  have hsz_eq : ∀ c < (scr0[fkhNc]?.getD 0#32).toNat, dk6Sz scr4 c = dk6Sz scr0 c := fun c hc => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv, (hcl_eq c hc).2.1]
  have hlit_eq : ∀ c < (scr0[fkhNc]?.getD 0#32).toNat, ∀ k,
      dk6Lit scr4 c k = dk6Lit scr0 c k := fun c hc k => by
    dsimp only [dk6Lit, dk6Off]; rw [hmv, (hcl_eq c hc).1, hge _ scr_ge4224_2]
  have hcl4 := dk6_clauses_congr hmv hnv hnc honc (hhd fkhAlen rfl) hcl_eq
    (fun _ _ => hge _ scr_ge4224) hinv.2.1
  have hu4 := dk6_units_congr hmv (by rw [hnc]; exact Nat.le_refl _) (hhd fkhNunits rfl)
    (fun _ _ => hge _ scr_ge4224) (fun c hc => by rw [(hcl_eq c hc).2.1]) hinv.2.2.1
  rcases hinv.2.2.2.1 with ⟨chs, hch⟩
  have hw4 : DefK6WatchesOk scr4 :=
    ⟨chs, dk6_watches_congr hmv hnv (by rw [hnc]; exact Nat.le_refl _)
      (fun _ _ => ⟨hge _ scr_ge4224, hge _ scr_ge4224⟩)
      (fun _ _ => ⟨hge _ scr_ge4224, hge _ scr_ge4224⟩)
      (fun c hc => ⟨hsz_eq c hc, fun _ => ⟨hlit_eq c hc 0, hlit_eq c hc 1⟩⟩) hch⟩
  have htr4 := dk6_trail_congr hmv hnv (by rw [hnc]; exact Nat.le_refl _)
    (hhd fkhLvl rfl) hte4 (hhd fkhIncons rfl)
    (fun _ _ => ⟨hge _ (Nat.le_add_right _ _), hge _ scr_ge4224⟩)
    (fun _ _ => hge _ scr_ge4224) (fun _ _ => hge _ scr_ge4224)
    (fun c hc => ⟨hsz_eq c hc, fun j hj => ⟨j, hj, hlit_eq c hc j⟩,
      fun l h => Exists.elim h fun m hm =>
        ⟨m, by rw [hsz_eq c hc]; exact hm.1, by rw [hlit_eq c hc m]; exact hm.2⟩⟩)
    hinv.2.2.2.2.1
  have hfl4 := dk6_flagsClean_congr hmv hnv (fun _ _ => by rw [hge _ scr_ge4224]) hinv.2.2.2.2.2
  have h4208 : scr4[fkhNana]?.getD 0#32 = 0#32 := by
    dsimp only [scr4, fkhNana]
    rw [List.getElem?_set_ne (d_true rfl), List.getElem?_set_ne (d_true rfl),
      List.getElem?_set_self (scr_len_set_lt (Nat.lt_of_lt_of_le (d_true rfl) hmin)),
      Option.getD_some]
  have h4209 : scr4[fkhNkl]?.getD 0#32 = 1#32 := by
    dsimp only [scr4, fkhNkl]
    rw [List.getElem?_set_ne (d_true rfl), List.getElem?_set_ne (d_true rfl),
      List.getElem?_set_ne (d_true rfl),
      List.getElem?_set_self (Nat.lt_of_lt_of_le (d_true rfl) hmin), Option.getD_some]
  have h4210 : scr4[fkhNres]?.getD 0#32 = 0#32 := by
    dsimp only [scr4, fkhNres]; rw [List.getElem?_set_ne (d_true rfl),
      List.getElem?_set_self (scr_len_set_lt (scr_len_set_lt
        (Nat.lt_of_lt_of_le (d_true rfl) hmin))), Option.getD_some]
  have h4212 : scr4[fkhOpen]?.getD 0#32 = 0#32 := by
    dsimp only [scr4, fkhOpen]
    rw [List.getElem?_set_self (scr_len_set_lt (scr_len_set_lt (scr_len_set_lt
      (Nat.lt_of_lt_of_le (d_true rfl) hmin)))), Option.getD_some]
  have hfilt0 : ((List.range (scr0[fkhTrlEnd]?.getD 0#32).toNat).filter fun j =>
      let v := (scr4[4224 + 5 * (scr4[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2
      decide ((scr4[4224 + v]?.getD 0#32).toNat = (scr4[fkhLvl]?.getD 0#32).toNat ∧
        (scr4[4224 + 6 * (scr4[fkhMaxV]?.getD 0#32).toNat + v]?.getD 0#32 &&& 2#32) ≠
          0#32)).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro j hj; rw [List.mem_range] at hj
    have hv_lt := n_div2_lt (htr4.2.2.2.2.2.1 j (by rw [hte4]; exact hj)).1
    simp [hfl4 _ hv_lt]
  refine ⟨⟨hcl4, hu4, hw4, htr4, by rw [hhd fkhLvl rfl]; exact hlvl,
    by rw [hte4]; exact Nat.le_refl _,
    by rw [h4208]; exact Nat.zero_le _, by rw [h4209]; exact d_true rfl,
    fun _ hai => by rw [h4208] at hai; exact absurd hai (Nat.not_lt_zero _),
    fun _ _ _ hj => by rw [h4208] at hj; exact absurd hj (Nat.not_lt_zero _),
    fun v hv => ⟨fun hnz => absurd (hfl4 v hv) hnz,
      fun h => Exists.elim h fun _ hai => by
        have h' := hai.1; rw [h4208] at h'; exact absurd h' (Nat.not_lt_zero _)⟩,
    fun _ _ hr => by rw [h4210] at hr; exact absurd hr (Nat.not_lt_zero _),
    fun _ => ⟨fun _ h1 h2 => by rw [h4209] at h2; exact absurd h2 (Nat.not_lt_of_ge h1),
      fun v hv hnz => absurd (hfl4 v hv) hnz⟩,
    by rw [h4212, hfilt0]; rfl⟩,
    ⟨honc, hmv, fun c hc => by
      have hc_nc := Nat.lt_of_lt_of_le hc hinv.2.1.2.1
      exact ⟨by dsimp only [dk6Aux]; rw [hmv, (hcl_eq c hc_nc).2.2], hsz_eq c hc_nc,
        fun k hk => ⟨k, by rw [hsz_eq c hc_nc]; exact hk, hlit_eq c hc_nc k⟩⟩⟩⟩

private theorem ana_base_sem {scr0 scr4 scra : List (BitVec 32)} {mv : Nat} {confl_cid : BitVec 32}
    (hmv4 : (scr4[fkhMaxV]?.getD 0#32).toNat = mv) (hmv_lo : 256 ≤ mv) (hmv_hi : mv ≤ 8192)
    (hfit4 : 4224 + 47 * mv + (scr4[fkhAcap]?.getD 0#32).toNat ≤ scr4.length)
    (hok4 : FidK6BufOk scr4)
    (h4eq : scr4 = (((scr0.set 4209 1#32).set 4208 0#32).set 4210 0#32).set 4212 0#32)
    (hpre : AnaPre scr0 confl_cid)
    (hfr : ∀ idx < scr4.length, idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
      (idx < 4224 + 6 * mv ∨ 4224 + 9 * mv ≤ idx) →
      (idx < 4224 + 43 * mv ∨ 4224 + 45 * mv ≤ idx) → scra[idx]? = scr4[idx]?)
    (hpost : DefK6AnaClPost scr4 confl_cid 4294967295#32 scra) :
    AnaResSem scr0 scra (scr0[fkhTrlEnd]?.getD 0#32).toNat := by
  have ⟨hinv4, horig4⟩ := ana_init_sem hpre; rw [← h4eq] at hinv4 horig4
  have hmin := fidK6BufOk_min_len hpre.1.1
  have hne4 : ∀ idx, idx ≠ 4208 → idx ≠ 4209 → idx ≠ 4210 → idx ≠ 4212 →
      scr4[idx]? = scr0[idx]? := fun idx h1 h2 h3 h4 => by
    rw [h4eq, List.getElem?_set_ne h4.symm, List.getElem?_set_ne h3.symm,
      List.getElem?_set_ne h1.symm, List.getElem?_set_ne h2.symm]
  have hge4 : ∀ idx, 4224 ≤ idx → scr4[idx]? = scr0[idx]? := fun _ h =>
    hne4 _ (n_ne_gt_d h rfl) (n_ne_gt_d h rfl) (n_ne_gt_d h rfl) (n_ne_gt_d h rfl)
  have hhd4 : ∀ i, decide (i ≠ 4208 ∧ i ≠ 4209 ∧ i ≠ 4210 ∧ i ≠ 4212) = true →
      scr4[i]? = scr0[i]? := fun i h => have hd := d_true h; hne4 i hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
  have h4210 : (scr4[fkhNres]?.getD 0#32).toNat = 0 := by
    rw [h4eq]; dsimp only [fkhNres]
    rw [List.getElem?_set_ne (d_true rfl), List.getElem?_set_self (scr_len_set_lt (scr_len_set_lt
      (Nat.lt_of_lt_of_le (d_true rfl) hmin))), Option.getD_some]; rfl
  have hcid4 : confl_cid.toNat < (scr4[fkhNc]?.getD 0#32).toNat := by
    rw [hhd4 fkhNc rfl]; exact hpre.2.2.1
  have hsz4 : dk6Sz scr4 confl_cid.toNat = dk6Sz scr0 confl_cid.toNat := by
    dsimp only [dk6Sz, dk6Meta]; rw [hhd4 fkhMaxV rfl, hge4 _ scr_ge4224]
  have hlit4 : ∀ k, dk6Lit scr4 confl_cid.toNat k = dk6Lit scr0 confl_cid.toNat k := fun k => by
    dsimp only [dk6Lit, dk6Off]; rw [hhd4 fkhMaxV rfl, hge4 _ scr_ge4224, hge4 _ scr_ge4224_2]
  have hcf4 : ∀ k < dk6Sz scr4 confl_cid.toNat,
      dk6Lit scr4 confl_cid.toNat k / 2 ≠ (4294967295#32).toNat →
      ∃ j < (scr0[fkhTrlEnd]?.getD 0#32).toNat,
        (scr4[4224 + 5 * (scr4[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat =
          dk6Lit scr4 confl_cid.toNat k ^^^ 1 := fun k hk _ => by
    rw [hsz4] at hk; rw [hlit4 k]
    obtain ⟨j, hj, htj⟩ := hpre.2.2.2 k hk
    exact ⟨j, hj, by rw [hhd4 fkhMaxV rfl, hge4 _ scr_ge4224]; exact htj⟩
  obtain ⟨hinva, hres_a, _, _, hmark_a⟩ := hpost (scr0[fkhTrlEnd]?.getD 0#32).toNat hinv4 hcid4 hcf4
  have horiga := ana_origPres_of_ana_cl hmv4 hmv_lo hfit4 hok4 hinv4.1 horig4 hfr
  refine ⟨hinva, horiga, fun hnr β hβ => ?_⟩
  have hmv_a : (scra[fkhMaxV]?.getD 0#32).toNat = mv := by rw [fr_hdr hfit4 hfr rfl, hmv4]
  have ⟨hnr_pos, _, hres0⟩ := hres_a (by rw [hmv4, ← hmv_a]; exact hnr)
  rw [h4210] at hnr_pos hres0
  have hsat_a := hβ 0 hnr_pos; rw [hmv_a, ← hmv4, hres0] at hsat_a
  obtain ⟨k, hk, hev⟩ := (ana_sat_of_ana_cl hmv4 hmv_lo hfit4 hok4 hinv4.1 hcid4 hfr).mp hsat_a
  have hl_lt := (hinv4.1.2.2.1 confl_cid.toNat hcid4).2.1 k hk
  have hnv_le := hinv4.1.1; rw [hmv4] at hnv_le
  have hne_skip : dk6Lit scr4 confl_cid.toNat k / 2 ≠ (4294967295#32).toNat :=
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (n_div2_lt hl_lt) hnv_le)
      (Nat.le_trans hmv_hi (d_true rfl)))
  obtain ⟨j, hj, htj⟩ := hcf4 k hk hne_skip
  have hmk := hmark_a k hk hne_skip
  have hte_a : (scra[fkhTrlEnd]?.getD 0#32).toNat = (scr0[fkhTrlEnd]?.getD 0#32).toNat := by
    rw [fr_hdr hfit4 hfr rfl, hhd4 fkhTrlEnd rfl]
  have hnv_a : scra[fkhNv]? = scr4[fkhNv]? := fr_hdr hfit4 hfr rfl
  have hte_le : (scr0[fkhTrlEnd]?.getD 0#32).toNat ≤ mv :=
    Nat.le_trans (hhd4 fkhTrlEnd rfl ▸ hinv4.2.2.2.1.1) hnv_le
  have htr_a := fr_reg 5 1 hfit4 hfr (k_mul1 (Nat.lt_of_lt_of_le hj hte_le)) rfl rfl rfl
  refine ⟨j, by rw [hte_a]; exact hj, ?_⟩
  dsimp only; rw [hmv_a, htr_a, ← hmv4, htj, fa1_nat_xor1_div2, hnv_a]
  exact ⟨n_div2_lt hl_lt, hmk, Or.inr hj, by rw [fa1_nat_xor1_inv]; exact hev⟩

private theorem ana_step_skip_sem {scr0 scrc : List (BitVec 32)} {mv idx' : Nat}
    (hmv : (scrc[fkhMaxV]?.getD 0#32).toNat = mv)
    (hsem : AnaResSem scr0 scrc (idx' + 1))
    (hskip : ¬ ((scrc[4224 + 5 * mv + idx']?.getD 0#32).toNat / 2 < (scrc[fkhNv]?.getD 0#32).toNat ∧
      (scrc[4224 + 6 * mv +
        (scrc[4224 + 5 * mv + idx']?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
      (scrc[4224 + (scrc[4224 + 5 * mv + idx']?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
        (scrc[fkhLvl]?.getD 0#32).toNat)) :
    AnaResSem scr0 scrc idx' := by
  rcases hsem with ⟨hinv, horig, hent⟩
  have htr_i := hinv.2.2.2.1.2.2.2.2.2.1 idx' hinv.2.2.2.2.2.1
  have hfilt : ((List.range (idx' + 1)).filter fun j =>
      let v := (scrc[4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2
      decide ((scrc[4224 + v]?.getD 0#32).toNat = (scrc[fkhLvl]?.getD 0#32).toNat ∧
        (scrc[4224 + 6 * (scrc[fkhMaxV]?.getD 0#32).toNat + v]?.getD 0#32 &&& 2#32) ≠
          0#32)).length =
      ((List.range idx').filter fun j =>
        let v := (scrc[4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2
        decide ((scrc[4224 + v]?.getD 0#32).toNat = (scrc[fkhLvl]?.getD 0#32).toNat ∧
          (scrc[4224 + 6 * (scrc[fkhMaxV]?.getD 0#32).toNat + v]?.getD 0#32 &&& 2#32) ≠
            0#32)).length := by
    rw [List.range_succ, List.filter_append, List.length_append]
    have hfalse : decide
        ((scrc[4224 +
          (scrc[4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + idx']?.getD 0#32).toNat / 2]?.getD
          0#32).toNat =
        (scrc[fkhLvl]?.getD 0#32).toNat ∧
        (scrc[4224 + 6 * (scrc[fkhMaxV]?.getD 0#32).toNat +
          (scrc[4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + idx']?.getD 0#32).toNat / 2]?.getD
          0#32 &&& 2#32) ≠ 0#32) = false := by
      rw [decide_eq_false_iff_not]
      intro ⟨h1, h2⟩; apply hskip; rw [← hmv]; exact ⟨n_div2_lt htr_i.1, h2, h1⟩
    simp only [List.filter_cons, List.filter_nil]
    change _ + (if decide _ then [idx'] else []).length = _; rw [hfalse]; simp
  refine ⟨⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1,
    Nat.le_of_succ_le hinv.2.2.2.2.2.1,
    hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.1,
    hinv.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.1,
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.1, by rw [← hfilt]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
    horig, fun hnr β hβ => ?_⟩
  obtain ⟨j, hj_te, hv_lt, hmk, hord, hev⟩ := hent hnr β hβ
  refine ⟨j, hj_te, hv_lt, hmk, ?_, hev⟩
  rcases hord with hlt_l | hlt_i
  · exact Or.inl hlt_l
  · by_cases hjeq : j = idx'
    · subst hjeq
      have hne_l :
          (scrc[4224 +
            (scrc[4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2]?.getD
            0#32).toNat ≠
          (scrc[fkhLvl]?.getD 0#32).toNat := fun heq =>
        hskip (by rw [← hmv]; exact ⟨hv_lt, hmk, heq⟩)
      exact Or.inl (Nat.lt_of_le_of_ne htr_i.2.2.2.1 hne_l)
    · exact Or.inr (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt_i) hjeq)

private theorem ana_dec_open_inv {scr0 scrc : List (BitVec 32)} {mv idx' : Nat}
    {openC : BitVec 32} (hmv : (scrc[fkhMaxV]?.getD 0#32).toNat = mv) (_hmv_lo : 256 ≤ mv)
    (hfit : 4224 + 47 * mv ≤ scrc.length)
    (hopen_gd : scrc[fkhOpen]?.getD 0#32 = openC)
    (hsem : AnaResSem scr0 scrc (idx' + 1))
    (hmatch : (scrc[4224 + 5 * mv + idx']?.getD 0#32).toNat / 2 < (scrc[fkhNv]?.getD 0#32).toNat ∧
      (scrc[4224 + 6 * mv +
        (scrc[4224 + 5 * mv + idx']?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
      (scrc[4224 + (scrc[4224 + 5 * mv + idx']?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
        (scrc[fkhLvl]?.getD 0#32).toNat) :
    let scrd := scrc.set 4212 (openC - 1#32)
    DefK6AnaInv scrd idx' ∧ DefK6OrigPres scr0 scrd ∧ AnaResEntails scrd (idx' + 1) := by
  intro scrd
  rcases hsem with ⟨hinv, horig, hent⟩
  have hfilt : ((List.range (idx' + 1)).filter fun j =>
      let v := (scrc[4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2
      decide ((scrc[4224 + v]?.getD 0#32).toNat = (scrc[fkhLvl]?.getD 0#32).toNat ∧
        (scrc[4224 + 6 * (scrc[fkhMaxV]?.getD 0#32).toNat + v]?.getD 0#32 &&& 2#32) ≠
          0#32)).length =
      ((List.range idx').filter fun j =>
        let v := (scrc[4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2
        decide ((scrc[4224 + v]?.getD 0#32).toNat = (scrc[fkhLvl]?.getD 0#32).toNat ∧
          (scrc[4224 + 6 * (scrc[fkhMaxV]?.getD 0#32).toNat + v]?.getD 0#32 &&& 2#32) ≠
            0#32)).length + 1 := by
    rw [List.range_succ, List.filter_append, List.length_append]
    have htrue : decide
        ((scrc[4224 +
          (scrc[4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + idx']?.getD 0#32).toNat / 2]?.getD
          0#32).toNat =
        (scrc[fkhLvl]?.getD 0#32).toNat ∧
        (scrc[4224 + 6 * (scrc[fkhMaxV]?.getD 0#32).toNat +
          (scrc[4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + idx']?.getD 0#32).toNat / 2]?.getD
          0#32 &&& 2#32) ≠ 0#32) = true := by
      rw [decide_eq_true_iff, hmv]; exact ⟨hmatch.2.2, hmatch.2.1⟩
    simp only [List.filter_cons, List.filter_nil]
    change _ + (if decide _ then [idx'] else []).length = _; rw [htrue]; simp
  have hopen_eq := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2; rw [hopen_gd, hfilt] at hopen_eq
  have hopen_sub : (openC - 1#32).toNat = openC.toNat - 1 :=
    scr_bv32_sub1 (hopen_eq ▸ Nat.succ_pos _)
  have hne : ∀ idx, idx ≠ 4212 → scrd[idx]? = scrc[idx]? := fun _ h => List.getElem?_set_ne h.symm
  have hge : ∀ idx, 4224 ≤ idx → scrd[idx]? = scrc[idx]? := fun _ h => hne _ (n_ne_gt_d h rfl)
  have hmv_d := hne fkhMaxV (d_true rfl); have hnv_d := hne fkhNv (d_true rfl)
  have hnc_d := hne fkhNc (d_true rfl); have honc_d := hne fkhOrigNc (d_true rfl)
  have hcl_eq : ∀ c < (scrc[fkhNc]?.getD 0#32).toNat,
      scrd[4224 + 29 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrc[4224 + 29 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scrd[4224 + 33 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrc[4224 + 33 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scrd[4224 + 37 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? =
        scrc[4224 + 37 * (scrc[fkhMaxV]?.getD 0#32).toNat + c]? := fun _ _ =>
    ⟨hge _ scr_ge4224, hge _ scr_ge4224, hge _ scr_ge4224⟩
  have hsz_eq : ∀ c, dk6Sz scrd c = dk6Sz scrc c := fun c => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv_d, hge _ scr_ge4224]
  have hlit_eq : ∀ c k, dk6Lit scrd c k = dk6Lit scrc c k := fun c k => by
    dsimp only [dk6Lit, dk6Off]; rw [hmv_d, hge _ scr_ge4224, hge _ scr_ge4224_2]
  have h4212 : scrd[fkhOpen]?.getD 0#32 = openC - 1#32 := by
    dsimp only [scrd, fkhOpen]
    rw [List.getElem?_set_self (Nat.lt_of_lt_of_le (d_true rfl)
      (Nat.le_trans (Nat.le_add_right _ _) hfit)), Option.getD_some]
  have hcl_d := dk6_clauses_congr hmv_d hnv_d hnc_d honc_d (hne fkhAlen (d_true rfl)) hcl_eq
    (fun _ _ => hge _ scr_ge4224) hinv.1
  have hu_d := dk6_units_congr hmv_d (by rw [hnc_d]; exact Nat.le_refl _)
    (hne fkhNunits (d_true rfl)) (fun _ _ => hge _ scr_ge4224)
    (fun c hc => by rw [(hcl_eq c hc).2.1]) hinv.2.1
  rcases hinv.2.2.1 with ⟨chs, hch⟩
  have hw_d : DefK6WatchesOk scrd :=
    ⟨chs, dk6_watches_congr hmv_d hnv_d (by rw [hnc_d]; exact Nat.le_refl _)
      (fun _ _ => ⟨hge _ scr_ge4224, hge _ scr_ge4224⟩)
      (fun _ _ => ⟨hge _ scr_ge4224, hge _ scr_ge4224⟩)
      (fun c _ => ⟨hsz_eq c, fun _ => ⟨hlit_eq c 0, hlit_eq c 1⟩⟩) hch⟩
  have htr_d := dk6_trail_congr hmv_d hnv_d (by rw [hnc_d]; exact Nat.le_refl _)
    (hne fkhLvl (d_true rfl)) (hne fkhTrlEnd (d_true rfl)) (hne fkhIncons (d_true rfl))
    (fun _ _ => ⟨hge _ (Nat.le_add_right _ _), hge _ scr_ge4224⟩)
    (fun _ _ => hge _ scr_ge4224) (fun _ _ => hge _ scr_ge4224)
    (fun c _ => ⟨hsz_eq c, fun j hj => ⟨j, hj, hlit_eq c j⟩,
      fun l h => Exists.elim h fun m hm =>
        ⟨m, by rw [hsz_eq c]; exact hm.1, by rw [hlit_eq c m]; exact hm.2⟩⟩)
    hinv.2.2.2.1
  have hfilt_d : ((List.range idx').filter fun j =>
      let v := (scrd[4224 + 5 * (scrd[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2
      decide ((scrd[4224 + v]?.getD 0#32).toNat = (scrd[fkhLvl]?.getD 0#32).toNat ∧
        (scrd[4224 + 6 * (scrd[fkhMaxV]?.getD 0#32).toNat + v]?.getD 0#32 &&& 2#32) ≠ 0#32)) =
      ((List.range idx').filter fun j =>
        let v := (scrc[4224 + 5 * (scrc[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2
        decide ((scrc[4224 + v]?.getD 0#32).toNat = (scrc[fkhLvl]?.getD 0#32).toNat ∧
          (scrc[4224 + 6 * (scrc[fkhMaxV]?.getD 0#32).toNat + v]?.getD 0#32 &&& 2#32) ≠ 0#32)) := by
    congr 1; funext j; dsimp only
    rw [hmv_d, hne fkhLvl (d_true rfl), hge _ scr_ge4224, hge _ (Nat.le_add_right _ _),
      hge _ scr_ge4224]
  refine ⟨⟨hcl_d, hu_d, hw_d, htr_d,
    by rw [hne fkhLvl (d_true rfl)]; exact hinv.2.2.2.2.1,
    by rw [hne fkhTrlEnd (d_true rfl)]; exact Nat.le_of_succ_le hinv.2.2.2.2.2.1,
    by rw [hne fkhNana (d_true rfl), hnv_d]; exact hinv.2.2.2.2.2.2.1,
    by rw [hne fkhNkl (d_true rfl)]; exact hinv.2.2.2.2.2.2.2.1,
    fun ai hai => by
      rw [hne fkhNana (d_true rfl)] at hai; rw [hmv_d, hnv_d, hge _ scr_ge4224]
      exact hinv.2.2.2.2.2.2.2.2.1 ai hai,
    fun i j hij hj => by
      rw [hne fkhNana (d_true rfl)] at hj; rw [hmv_d, hge _ scr_ge4224, hge _ scr_ge4224]
      exact hinv.2.2.2.2.2.2.2.2.2.1 i j hij hj,
    fun v hv => by
      rw [hnv_d] at hv; rw [hmv_d, hne fkhNana (d_true rfl), hge _ scr_ge4224]
      have h1 := hinv.2.2.2.2.2.2.2.2.2.2.1 v hv
      exact ⟨fun h => Exists.elim (h1.mp h) fun ai hai =>
          ⟨ai, hai.1, by rw [hge _ scr_ge4224]; exact hai.2⟩,
        fun h => Exists.elim h fun ai hai =>
          h1.mpr ⟨ai, hai.1, by rw [hge _ scr_ge4224] at hai; exact hai.2⟩⟩,
    fun hnr r hr => by
      rw [hmv_d, hne fkhNres (d_true rfl)] at hnr; rw [hne fkhNres (d_true rfl)] at hr
      rw [hmv_d, hnc_d, hge _ scr_ge4224]; exact hinv.2.2.2.2.2.2.2.2.2.2.2.1 hnr r hr,
    fun hnkl => by
      rw [hmv_d, hne fkhNkl (d_true rfl)] at hnkl
      have ⟨h1, h2⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 hnkl
      refine ⟨fun k hk1 hk2 => by
        rw [hne fkhNkl (d_true rfl)] at hk2
        dsimp only; rw [hmv_d, hnv_d, hne fkhLvl (d_true rfl), hne fkhTrlEnd (d_true rfl),
          hge _ scr_ge4224, hge _ (Nat.le_add_right _ _)]
        have ⟨a, b, j, hj, c⟩ := h1 k hk1 hk2
        exact ⟨a, b, j, hj, by rw [hge _ scr_ge4224]; exact c⟩,
        fun v hv hmk hlv l hdiv hval => by
          rw [hnv_d] at hv; rw [hmv_d, hge _ scr_ge4224] at hmk hval
          rw [hne fkhLvl (d_true rfl), hge _ (Nat.le_add_right _ _)] at hlv
          obtain ⟨k, hk1, hk2, hkl⟩ := h2 v hv hmk hlv l hdiv hval
          exact ⟨k, hk1, by rw [hne fkhNkl (d_true rfl)]; exact hk2,
            by rw [hmv_d, hge _ scr_ge4224]; exact hkl⟩⟩,
    by rw [h4212, hopen_sub, hfilt_d, hopen_eq, Nat.add_sub_cancel]⟩,
    dk6_origPres_trans horig ⟨honc_d, hmv_d, fun c hc => by
      have hc_nc := Nat.lt_of_lt_of_le hc hinv.1.2.1
      exact ⟨by dsimp only [dk6Aux]; rw [hmv_d, (hcl_eq c hc_nc).2.2], hsz_eq c,
        fun k hk => ⟨k, by rw [hsz_eq c]; exact hk, hlit_eq c k⟩⟩⟩,
    fun hnr β hβ => by
      rw [hmv_d, hne fkhNres (d_true rfl)] at hnr
      have hβ' : ∀ r < (scrc[fkhNres]?.getD 0#32).toNat, dk6Sat β scrc
        (scrc[4224 + 43 * (scrc[fkhMaxV]?.getD 0#32).toNat + r]?.getD 0#32).toNat := fun r hr => by
        have h1 := hβ r (by rw [hne fkhNres (d_true rfl)]; exact hr)
        rw [hmv_d, hge _ scr_ge4224] at h1
        dsimp only [dk6Sat] at h1 ⊢; simp only [hsz_eq, hlit_eq] at h1; exact h1
      obtain ⟨j, hj, hv_lt, hmk, hord, hev⟩ := hent hnr β hβ'
      refine ⟨j, by rw [hne fkhTrlEnd (d_true rfl)]; exact hj, ?_⟩
      dsimp only
      rw [hmv_d, hnv_d, hne fkhLvl (d_true rfl), hge _ scr_ge4224,
        hge _ (Nat.le_add_right _ _), hge _ scr_ge4224]
      exact ⟨hv_lt, hmk, hord, hev⟩⟩

private theorem ana_break_uip_sem {scr0 scrd : List (BitVec 32)} {mv idx' : Nat}
    {p : BitVec 32} (hmv : (scrd[fkhMaxV]?.getD 0#32).toNat = mv)
    (hp_gd : scrd[4224 + 5 * mv + idx']?.getD 0#32 = p)
    (hinv : DefK6AnaInv scrd idx') (horig : DefK6OrigPres scr0 scrd)
    (hent : AnaResEntails scrd (idx' + 1))
    (hi_te : idx' < (scrd[fkhTrlEnd]?.getD 0#32).toNat)
    (hlvl_p : (scrd[4224 + p.toNat / 2]?.getD 0#32).toNat = (scrd[fkhLvl]?.getD 0#32).toNat)
    (hstop : scrd[fkhOpen]?.getD 0#32 = 0#32 ∨
      scrd[4224 + mv + p.toNat / 2]?.getD 0#32 = 0xFFFFFFFF#32) :
    AnaPostResSem scr0 scrd (p ^^^ 1#32) := by
  have htr_i := hinv.2.2.2.1.2.2.2.2.2.1 idx' hi_te; rw [hmv, hp_gd] at htr_i
  have huip_n : (p ^^^ 1#32).toNat = p.toNat ^^^ 1 := by rw [fa1_bv32_xor1_toNat, fa1_nat_xor1_eq]
  have huip_div : (p ^^^ 1#32).toNat / 2 = p.toNat / 2 := by rw [huip_n, fa1_nat_xor1_div2]
  have huip_lt := fa1_bv32_xor1_lt p htr_i.1
  have hno_clvl : ∀ j < idx',
      (scrd[4224 + 6 * mv +
        (scrd[4224 + 5 * mv + j]?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 →
      (scrd[4224 + (scrd[4224 + 5 * mv + j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat <
        (scrd[fkhLvl]?.getD 0#32).toNat := by
    intro j hj hmk
    have htr_j := hinv.2.2.2.1.2.2.2.2.2.1 j (Nat.lt_trans hj hi_te)
    have hle_j : (scrd[4224 + (scrd[4224 + 5 * mv + j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
        (scrd[fkhLvl]?.getD 0#32).toNat := by rw [← hmv]; exact htr_j.2.2.2.1
    rcases hstop with hopen0 | hrsn_inv
    · have hfilt0 := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2; rw [hopen0] at hfilt0
      have hff := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp hfilt0.symm)
        j (List.mem_range.mpr hj)
      dsimp only at hff; rw [decide_eq_true_iff, hmv] at hff
      exact Nat.lt_of_le_of_ne hle_j (fun heq => hff ⟨heq, hmk⟩)
    · have hdec := hinv.2.2.2.1.2.2.2.2.2.2.2.2.1 idx' j hj hi_te
      dsimp only at hdec; rw [hmv, hp_gd] at hdec
      have hne_l : scrd[4224 + (scrd[4224 + 5 * mv + j]?.getD 0#32).toNat / 2]?.getD 0#32 ≠
          scrd[4224 + p.toNat / 2]?.getD 0#32 := fun heq =>
        hdec (by rw [hlvl_p]; exact hinv.2.2.2.2.1) heq hrsn_inv
      exact Nat.lt_of_le_of_ne hle_j (fun heq =>
        hne_l (BitVec.eq_of_toNat_eq (by rw [heq, hlvl_p])))
  refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, horig, hinv.2.2.2.2.1,
    hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.1,
    hinv.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.2.1,
    fun _ => ⟨huip_lt, by rw [huip_div]; exact hlvl_p, fun hnkl =>
      ⟨(hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 hnkl).1, fun hnr β hβ => ?_⟩⟩⟩
  obtain ⟨j, hj_te, hv_lt, hmk, hord, hev⟩ := hent hnr β hβ
  by_cases hjeq : j = idx'
  · subst hjeq; left; rw [hmv, hp_gd] at hev; rw [huip_n]; exact hev
  · right
    have hlt_clvl :
        (scrd[4224 +
          (scrd[4224 + 5 * (scrd[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat / 2]?.getD
          0#32).toNat <
        (scrd[fkhLvl]?.getD 0#32).toNat := by
      rcases hord with h1 | h1
      · exact h1
      · rw [hmv] at hmk ⊢; exact hno_clvl j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) hjeq) hmk
    have htr_j := hinv.2.2.2.1.2.2.2.2.2.1 j hj_te
    obtain ⟨k, hk1, hk2, hkl⟩ := (hinv.2.2.2.2.2.2.2.2.2.2.2.2.1 hnkl).2 _ hv_lt hmk hlt_clvl
      ((scrd[4224 + 5 * (scrd[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat ^^^ 1)
      (fa1_nat_xor1_div2 _) htr_j.2.2.1
    exact ⟨k, hk1, hk2, by rw [hkl]; exact hev⟩

private theorem ana_step_res_sem {scr0 scrd scre : List (BitVec 32)} {mv idx' : Nat}
    {p rsn : BitVec 32} (hmv : (scrd[fkhMaxV]?.getD 0#32).toNat = mv) (hmv_lo : 256 ≤ mv)
    (hfit : 4224 + 47 * mv + (scrd[fkhAcap]?.getD 0#32).toNat ≤ scrd.length)
    (hokd : FidK6BufOk scrd)
    (hp_gd : scrd[4224 + 5 * mv + idx']?.getD 0#32 = p)
    (hrsn_gd : scrd[4224 + mv + p.toNat / 2]?.getD 0#32 = rsn)
    (hrsn_ne : rsn ≠ 4294967295#32)
    (hinvd : DefK6AnaInv scrd idx') (horigd : DefK6OrigPres scr0 scrd)
    (hentd : AnaResEntails scrd (idx' + 1))
    (hi_te : idx' < (scrd[fkhTrlEnd]?.getD 0#32).toNat)
    (hfr : ∀ idx < scrd.length, idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
      (idx < 4224 + 6 * mv ∨ 4224 + 9 * mv ≤ idx) →
      (idx < 4224 + 43 * mv ∨ 4224 + 45 * mv ≤ idx) → scre[idx]? = scrd[idx]?)
    (hpost : DefK6AnaClPost scrd rsn (p >>> 1#32) scre) :
    AnaResSem scr0 scre idx' := by
  have htr_i := hinvd.2.2.2.1.2.2.2.2.2.1 idx' hi_te
  have hrsn_prop := hinvd.2.2.2.1.2.2.2.2.2.2.2.2.2.1 idx' hi_te
  dsimp only at htr_i hrsn_prop; rw [hmv, hp_gd] at htr_i hrsn_prop
  have hnv_le : (scrd[fkhNv]?.getD 0#32).toNat ≤ mv := hmv ▸ hinvd.1.1
  have hbge : 4224 + 47 * mv ≤ scrd.length := Nat.le_trans (Nat.le_add_right _ _) hfit
  have hrsn_d : scrd[4224 + mv + p.toNat / 2]?.getD 0xFFFFFFFF#32 = rsn := by
    have hlt_r := Nat.lt_of_lt_of_le
      (k_r1_lt 47 (Nat.lt_of_lt_of_le (n_div2_lt htr_i.1) hnv_le) rfl) hbge
    rw [List.getElem?_eq_getElem hlt_r, Option.getD_some] at hrsn_gd ⊢; exact hrsn_gd
  rw [hrsn_d] at hrsn_prop
  have hrsn_ok : rsn.toNat < (scrd[fkhNc]?.getD 0#32).toNat ∧
      (∃ k < dk6Sz scrd rsn.toNat, dk6Lit scrd rsn.toNat k = p.toNat) ∧
      ∀ k < dk6Sz scrd rsn.toNat, dk6Lit scrd rsn.toNat k ≠ p.toNat →
        ∃ j < idx', (scrd[4224 + 5 * mv + j]?.getD 0#32).toNat = dk6Lit scrd rsn.toNat k ^^^ 1 := by
    rcases hrsn_prop with ⟨hinv_r, _⟩ | hok_r
    · exact absurd hinv_r hrsn_ne
    · exact hok_r
  have hskip_n : (p >>> 1#32).toNat = p.toNat / 2 := scr_bv32_lshr1_nat p
  have hpre_cl : ∀ k < dk6Sz scrd rsn.toNat, dk6Lit scrd rsn.toNat k / 2 ≠ (p >>> 1#32).toNat →
      ∃ j < idx', (scrd[4224 + 5 * (scrd[fkhMaxV]?.getD 0#32).toNat + j]?.getD 0#32).toNat =
        dk6Lit scrd rsn.toNat k ^^^ 1 := fun k hk hne => by
    rw [hmv]; exact hrsn_ok.2.2 k hk (fun heq => hne (by rw [heq, hskip_n]))
  obtain ⟨hinve, hres_e, _, hmk_mono, hmk_cl⟩ := hpost idx' hinvd hrsn_ok.1 hpre_cl
  have horige := ana_origPres_of_ana_cl hmv hmv_lo hfit hokd hinvd.1 horigd hfr
  refine ⟨hinve, horige, fun hnr β hβ => ?_⟩
  have hmv_e : (scre[fkhMaxV]?.getD 0#32).toNat = mv := by rw [fr_hdr hfit hfr rfl, hmv]
  have hnv_e : scre[fkhNv]? = scrd[fkhNv]? := fr_hdr hfit hfr rfl
  have hlvl_e : scre[fkhLvl]? = scrd[fkhLvl]? := fr_hdr hfit hfr rfl
  have hte_e : scre[fkhTrlEnd]? = scrd[fkhTrlEnd]? := fr_hdr hfit hfr rfl
  have hte_le := Nat.le_trans hinvd.2.2.2.1.1 hnv_le
  have htr_e : ∀ j < mv, scre[4224 + 5 * mv + j]? = scrd[4224 + 5 * mv + j]? := fun _ hj =>
    fr_reg 5 1 hfit hfr (k_mul1 hj) rfl rfl rfl
  have hlv_e : ∀ v < mv, scre[4224 + v]? = scrd[4224 + v]? := fun _ hv => by
    have h := fr_reg 0 1 hfit hfr (k_mul1 hv) rfl rfl rfl; rwa [Nat.zero_mul, Nat.add_zero] at h
  have ⟨hnr_lt, hres_old, hres_new⟩ := hres_e (by rw [hmv, ← hmv_e]; exact hnr)
  have hnr_d : (scrd[fkhNres]?.getD 0#32).toNat ≤ 2 * (scrd[fkhMaxV]?.getD 0#32).toNat :=
    hmv.symm ▸ Nat.le_of_lt (Nat.lt_of_lt_of_le hnr_lt (hmv_e ▸ hnr))
  have hβd : ∀ r < (scrd[fkhNres]?.getD 0#32).toNat, dk6Sat β scrd
      (scrd[4224 + 43 * (scrd[fkhMaxV]?.getD 0#32).toNat + r]?.getD 0#32).toNat := fun r hr => by
    have h1 := hβ r (Nat.lt_trans hr hnr_lt); rw [hmv_e, ← hmv, hres_old r hr] at h1
    exact (ana_sat_of_ana_cl hmv hmv_lo hfit hokd hinvd.1
      (hinvd.2.2.2.2.2.2.2.2.2.2.2.1 hnr_d r hr) hfr).mp h1
  have hsat_rsn : dk6Sat β scrd rsn.toNat := by
    have h1 := hβ (scrd[fkhNres]?.getD 0#32).toNat hnr_lt; rw [hmv_e, ← hmv, hres_new] at h1
    exact (ana_sat_of_ana_cl hmv hmv_lo hfit hokd hinvd.1 hrsn_ok.1 hfr).mp h1
  obtain ⟨j, hj_te, hv_lt, hmk, hord, hev⟩ := hentd hnr_d β hβd
  by_cases hjeq : j = idx'
  · subst hjeq; rw [hmv, hp_gd] at hev
    have hfp : evalLitVal β p.toNat = false := by
      dsimp only [evalLitVal, litVar, litSign] at hev ⊢
      rw [fa1_nat_xor1_div2, n_xor1_mod2] at hev
      rcases Nat.mod_two_eq_zero_or_one p.toNat with hpm | hpm <;>
        (rw [hpm] at hev ⊢; cases hβv : β (p.toNat / 2) <;> simp [hβv] at hev ⊢)
    obtain ⟨k, hk, hev_k⟩ := hsat_rsn
    have hne_p : dk6Lit scrd rsn.toNat k ≠ p.toNat := fun heq => by
      rw [heq, hfp] at hev_k; exact Bool.false_ne_true hev_k
    obtain ⟨j', hj'_lt, htj'⟩ := hrsn_ok.2.2 k hk hne_p
    have hne_div : dk6Lit scrd rsn.toNat k / 2 ≠ (p >>> 1#32).toNat := fun heq => by
      rw [hskip_n] at heq
      have hnd := (hinvd.2.2.2.1.2.2.2.2.2.2.1 j' j hj'_lt hi_te).1
      rw [hmv, hp_gd, htj', fa1_nat_xor1_div2] at hnd; exact hnd heq
    have hmk' := hmk_cl k hk hne_div
    have hl_lt := (hinvd.1.2.2.1 rsn.toNat hrsn_ok.1).2.1 k hk
    have hj'_te := Nat.lt_trans hj'_lt hi_te
    refine ⟨j', by rw [hte_e]; exact hj'_te, ?_⟩
    dsimp only; rw [hmv_e, htr_e j' (Nat.lt_of_lt_of_le hj'_te hte_le), htj',
      fa1_nat_xor1_div2, hnv_e]
    exact ⟨n_div2_lt hl_lt, by rw [← hmv]; exact hmk', Or.inr hj'_lt,
      by rw [fa1_nat_xor1_inv]; exact hev_k⟩
  · refine ⟨j, by rw [hte_e]; exact hj_te, ?_⟩
    dsimp only; rw [hmv_e, htr_e j (Nat.lt_of_lt_of_le hj_te hte_le), hnv_e, hlvl_e]
    rw [hmv] at hv_lt hmk hord hev
    exact ⟨hv_lt,
      by rw [← hmv]; exact hmk_mono _ (by rw [hmv]; exact hv_lt) (by rw [hmv]; exact hmk),
      by rw [hlv_e _ (Nat.lt_of_lt_of_le hv_lt hnv_le)]
         exact hord.imp id (fun h => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hjeq), hev⟩

private theorem ana_break_step {scr0 scrc : List (BitVec 32)} {mv : BitVec 32} {idx' : Nat}
    {nv clvl slit openC : BitVec 32}
    (hmv_c : (scrc[fkhMaxV]?.getD 0#32).toNat = mv.toNat) (hmv_lo : 256 ≤ mv.toNat)
    (hfit : 4224 + 47 * mv.toNat ≤ scrc.length)
    (hnv_c : scrc[fkhNv]?.getD 0#32 = nv) (hopen_gd : scrc[fkhOpen]?.getD 0#32 = openC)
    (hslit_gd : scrc[4224 + 5 * mv.toNat + idx']?.getD 0#32 = slit)
    (hpv_lt : slit.toNat / 2 < nv.toNat)
    (hfl_nz : (scrc[4224 + 6 * mv.toNat + slit.toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32)
    (hlv_eq : scrc[4224 + slit.toNat / 2]?.getD 0#32 = clvl)
    (hsem1 : AnaResSem scr0 scrc (idx' + 1)) (hlvl1 : scrc[fkhLvl]?.getD 0#32 = clvl)
    (hstop : openC - 1#32 = 0#32 ∨
      (scrc.set 4212 (openC - 1#32))[4224 + mv.toNat + slit.toNat / 2]?.getD 0#32 = 4294967295#32) :
    AnaPostResSem scr0 (scrc.set 4212 (openC - 1#32)) (slit ^^^ 1#32) := by
  have hmatch :
      (scrc[4224 + 5 * mv.toNat + idx']?.getD 0#32).toNat / 2 < (scrc[fkhNv]?.getD 0#32).toNat ∧
      (scrc[4224 + 6 * mv.toNat +
        (scrc[4224 + 5 * mv.toNat + idx']?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
      (scrc[4224 + (scrc[4224 + 5 * mv.toNat + idx']?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
        (scrc[fkhLvl]?.getD 0#32).toNat := by
    rw [hslit_gd, hnv_c, hlvl1, hlv_eq]; exact ⟨hpv_lt, hfl_nz, rfl⟩
  have ⟨hinvd, horigd, hentd⟩ := ana_dec_open_inv hmv_c hmv_lo hfit hopen_gd hsem1 hmatch
  have hne_d : ∀ idx, idx ≠ 4212 → (scrc.set 4212 (openC - 1#32))[idx]? = scrc[idx]? :=
    fun _ h => List.getElem?_set_ne h.symm
  exact ana_break_uip_sem
    (hmv := by rw [hne_d fkhMaxV (d_true rfl), hmv_c])
    (hp_gd := by rw [hne_d _ (n_ne_gt_d scr_ge4224 rfl)]; exact hslit_gd)
    hinvd horigd hentd
    (by rw [hne_d fkhTrlEnd (d_true rfl)]; exact hsem1.1.2.2.2.2.2.1)
    (by rw [hne_d _ (n_ne_gt_d (Nat.le_add_right _ _) rfl), hne_d fkhLvl (d_true rfl),
      hlvl1, hlv_eq])
    (hstop.imp (fun h0 => by
      dsimp only [fkhOpen]
      rw [List.getElem?_set_self (Nat.lt_of_lt_of_le (d_true rfl)
        (Nat.le_trans (Nat.le_add_right _ _) hfit)), Option.getD_some, h0]) id)

private theorem ana_call_step {scr0 scrc scre : List (BitVec 32)} {mv : BitVec 32} {idx' : Nat}
    {nv clvl slit openC rsn : BitVec 32}
    (hmv_c : (scrc[fkhMaxV]?.getD 0#32).toNat = mv.toNat) (hmv_lo : 256 ≤ mv.toNat)
    (hbufd : FidK6BufOk (scrc.set 4212 (openC - 1#32)))
    (hnv_c : scrc[fkhNv]?.getD 0#32 = nv) (hopen_gd : scrc[fkhOpen]?.getD 0#32 = openC)
    (hslit_gd : scrc[4224 + 5 * mv.toNat + idx']?.getD 0#32 = slit)
    (hpv_lt : slit.toNat / 2 < nv.toNat)
    (hfl_nz : (scrc[4224 + 6 * mv.toNat + slit.toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32)
    (hlv_eq : scrc[4224 + slit.toNat / 2]?.getD 0#32 = clvl)
    (hrsn_gd : (scrc.set 4212 (openC - 1#32))[4224 + mv.toNat + slit.toNat / 2]?.getD 0#32 = rsn)
    (hrsn_ne : rsn ≠ 4294967295#32)
    (hsem1 : AnaResSem scr0 scrc (idx' + 1)) (hlvl1 : scrc[fkhLvl]?.getD 0#32 = clvl)
    (hfr_e : ∀ idx < (scrc.set 4212 (openC - 1#32)).length,
      idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
      (idx < 4224 + 6 * mv.toNat ∨ 4224 + 9 * mv.toNat ≤ idx) →
      (idx < 4224 + 43 * mv.toNat ∨ 4224 + 45 * mv.toNat ≤ idx) →
      scre[idx]? = (scrc.set 4212 (openC - 1#32))[idx]?)
    (hpost_e : DefK6AnaClPost (scrc.set 4212 (openC - 1#32)) rsn (slit >>> 1#32) scre) :
    AnaResSem scr0 scre idx' ∧ scre[fkhLvl]?.getD 0#32 = clvl := by
  have hne_d : ∀ idx, idx ≠ 4212 → (scrc.set 4212 (openC - 1#32))[idx]? = scrc[idx]? :=
    fun _ h => List.getElem?_set_ne h.symm
  have hmv_d : ((scrc.set 4212 (openC - 1#32))[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
    rw [hne_d fkhMaxV (d_true rfl), hmv_c]
  have hfitd := fidK6BufOk_fit hbufd; rw [hmv_d] at hfitd
  have hfit_c : 4224 + 47 * mv.toNat ≤ scrc.length :=
    Nat.le_trans (Nat.le_add_right _ _) (List.length_set ▸ hfitd)
  have hmatch :
      (scrc[4224 + 5 * mv.toNat + idx']?.getD 0#32).toNat / 2 < (scrc[fkhNv]?.getD 0#32).toNat ∧
      (scrc[4224 + 6 * mv.toNat +
        (scrc[4224 + 5 * mv.toNat + idx']?.getD 0#32).toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
      (scrc[4224 + (scrc[4224 + 5 * mv.toNat + idx']?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
        (scrc[fkhLvl]?.getD 0#32).toNat := by
    rw [hslit_gd, hnv_c, hlvl1, hlv_eq]; exact ⟨hpv_lt, hfl_nz, rfl⟩
  have ⟨hinvd, horigd, hentd⟩ := ana_dec_open_inv hmv_c hmv_lo hfit_c hopen_gd hsem1 hmatch
  refine ⟨ana_step_res_sem hmv_d hmv_lo hfitd hbufd
    (by rw [hne_d _ (n_ne_gt_d scr_ge4224 rfl)]; exact hslit_gd) hrsn_gd hrsn_ne hinvd horigd hentd
    (by rw [hne_d fkhTrlEnd (d_true rfl)]; exact hsem1.1.2.2.2.2.2.1) hfr_e hpost_e, ?_⟩
  rw [fr_hdr hfitd hfr_e rfl, hne_d fkhLvl (d_true rfl), hlvl1]

/-! ## 2. FrameCalc WP Proof of `kissat_def_kitten_analyze` -/

private theorem anaPost_to_ret {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {scr0 scrd : List (BitVec 32)} {mv confl_cid : BitVec 32} (_h4214 : 4214 < scr0.length)
    (hmv_eq : scr0[4214]?.getD 0#32 = mv)
    (hokd : FidK6BufOk scrd) (hpd : FidAnaPost scr0 mv.toNat scrd)
    (hsemd : DefK6AnaPost scr0 confl_cid scrd)
    {Q : Post [Ty.bool]} {ok : Bool} {md : Mem 64}
    (hmd : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrd ⋆ R) md)
    (hK : ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
      FidK6BufOk scr' → scr'.length = scr0.length →
      (∀ i < 4193, scr'[i]? = scr0[i]?) →
      scr'[fkhOrigNc]? = scr0[fkhOrigNc]? →
      (scr0[fkhNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat →
      (∀ cid < (scr0[fkhNc]?.getD 0#32).toNat,
        scr'[4224 + 37 * (scr0[fkhMaxV]?.getD 0#32).toNat + cid]? =
          scr0[4224 + 37 * (scr0[fkhMaxV]?.getD 0#32).toNat + cid]?) →
      scr'[fkhIncons]? = scr0[fkhIncons]? → scr'[fkhTickLim]? = scr0[fkhTickLim]? →
      scr'[fkhAcap]? = scr0[fkhAcap]? →
      scr'[fkhPhase]? = scr0[fkhPhase]? → scr'[fkhMaxV]? = scr0[fkhMaxV]? →
      scr'[fkhMaxCl]? = scr0[fkhMaxCl]? → scr'[fkhMaxOrig]? = scr0[fkhMaxOrig]? →
      DefK6AnaPost scr0 confl_cid scr' →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q (ok, ()) m') :
    Q (ok, ()) md := by
  have hmv_nat : (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
    unfold fkhMaxV; rw [hmv_eq]
  rw [hmv_nat] at hK
  exact hK ok scrd md hokd hpd.1 hpd.2.1 hpd.2.2.1 hpd.2.2.2.1 hpd.2.2.2.2.1
    hpd.2.2.2.2.2.1 hpd.2.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2.1
    hpd.2.2.2.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2.2.2.1 hpd.2.2.2.2.2.2.2.2.2.2.1
    hpd.2.2.2.2.2.2.2.2.2.2.2 hsemd hmd

private theorem scr_jnz_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (ht : a = b → wp Γ Q X e₁ m) (hf : a ≠ b → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq i32 .bool rfl) (Arg.var a, Arg.var b, ())) fun p =>
      .jnz (Arg.var p.fst) e₁ e₂) m :=
  FC.Head.head_wp_cmp_eq rfl rfl <| FC.Head.head_wp_jnz rfl
    (fun h => ht (beq_iff_eq.mp h)) (fun h => hf (beq_eq_false_iff_ne.mp h))

private def AnaUipJoinInv (h : FullHdr) (hp : BitVec 64) (R : Mem 64 → Prop)
    (scr0 : List (BitVec 32)) (mv confl_cid clvl i : BitVec 32) :
    Tup Val [i32] → Mem 64 → Prop :=
  fun _ md => ∃ scrd,
    FidAnaInv scr0 mv.toNat scrd ∧
    (AnaPre scr0 confl_cid → AnaResSem scr0 scrd (i - 1#32).toNat ∧
      scrd[fkhLvl]?.getD 0#32 = clvl) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrd ⋆ R) md

private c0_subexpr_slice! anaPrologueSub from kissat_def_kitten_analyze_body at []
  cut [cont at [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
                to_store, storeSkip, to_store, storeSkip,
                to_store, storeSkip, to_store, storeSkip]]

private theorem ana_prologue_wp {Γ : Env} {Q : Post [Ty.bool]} {X : XPost}
    {hp : BitVec 64} {h : FullHdr}
    {scr0 : List (BitVec 32)} {R : Mem 64 → Prop} {m0 : Mem 64}
    {cont : Val i64 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 →
      Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 → Val i32 →
      Val i32 → Expr Val Cont [Ty.bool]}
    (hok : FidK6BufOk scr0)
    (h4214 : 4214 < scr0.length) (h4192 : 4192 < scr0.length)
    (hm0 : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr0 ⋆ R) m0)
    (hret_false : Q (false, ()) m0)
    (hCont : ∀ (scr4 : List (BitVec 32)) (m4 : Mem 64),
      (scr0[4192]'h4192).toNat ≤ (scr0[4214]'h4214).toNat →
      FidAnaInv scr0 (scr0[4214]'h4214).toNat scr4 →
      scr4 = (((scr0.set 4209 1#32).set 4208 0#32).set 4210 0#32).set 4212 0#32 →
      scr4[fkhTrlEnd]? = scr0[fkhTrlEnd]? →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr4 ⋆ R) m4 →
      wp Γ Q X (cont h.scratch_buf (scr0[4214]'h4214) (scr0[4192]'h4192)
        ((scr0[4214]'h4214) <<< 2#32) ((scr0[4214]'h4214) <<< 1#32)
        (4224#32 + (scr0[4214]'h4214)) (4224#32 + 5#32 * (scr0[4214]'h4214))
        (4224#32 + 6#32 * (scr0[4214]'h4214)) (4224#32 + 7#32 * (scr0[4214]'h4214))
        (4224#32 + 8#32 * (scr0[4214]'h4214)) (4224#32 + 29#32 * (scr0[4214]'h4214))
        (4224#32 + 33#32 * (scr0[4214]'h4214)) (4224#32 + 37#32 * (scr0[4214]'h4214))
        (4224#32 + 43#32 * (scr0[4214]'h4214)) (4224#32 + 47#32 * (scr0[4214]'h4214))) m4) :
    wp Γ Q X (anaPrologueSub hp cont) m0 := by
  have hmin : fidK6MinLen ≤ scr0.length := fidK6BufOk_min_len hok
  have h4209_lt : 4209 < scr0.length := Nat.lt_of_lt_of_le (d_true rfl) hmin
  have h4208_lt : 4208 < (scr0.set 4209 1#32).length :=
    scr_len_set_lt (Nat.lt_of_lt_of_le (d_true rfl) hmin)
  have h4210_lt : 4210 < ((scr0.set 4209 1#32).set 4208 0#32).length :=
    scr_len_set_lt (scr_len_set_lt (Nat.lt_of_lt_of_le (d_true rfl) hmin))
  have h4212_lt : 4212 < (((scr0.set 4209 1#32).set 4208 0#32).set 4210 0#32).length :=
    scr_len_set_lt (scr_len_set_lt (scr_len_set_lt (Nat.lt_of_lt_of_le (d_true rfl) hmin)))
  unfold anaPrologueSub
  sym =>
    fsteps_nogrp
    ftactic =>
      have hnv_le : (scr0[4192]'h4192).toNat ≤ (scr0[4214]'h4214).toNat :=
        Nat.le_of_not_lt (by assumption)
      generalize hscr4_def :
        ((((scr0.set 4209 1#32).set 4208 0#32).set 4210 0#32).set 4212 0#32) = scr4
      have hk4 : FidAnaInv scr0 (scr0[4214]'h4214).toNat scr4 :=
        fidAnaInv_eq_set hscr4_def.symm (Or.inr (Or.inr (Or.inl rfl)))
          (fidAnaInv_eq_set rfl (Or.inr (Or.inl ⟨d_true rfl, d_true rfl⟩))
            (fidAnaInv_eq_set rfl (Or.inr (Or.inl ⟨d_true rfl, d_true rfl⟩))
              (fidAnaInv_eq_set rfl (Or.inr (Or.inl ⟨d_true rfl, d_true rfl⟩))
                (fidAnaInv_refl _ _))))
      have hte4 : scr4[fkhTrlEnd]? = scr0[fkhTrlEnd]? := by
        rw [← hscr4_def]; unfold fkhTrlEnd
        rw [List.getElem?_set_ne (d_true rfl), List.getElem?_set_ne (d_true rfl),
          List.getElem?_set_ne (d_true rfl), List.getElem?_set_ne (d_true rfl)]
      dsimp only
      refine hCont scr4 _ hnv_le hk4 hscr4_def.symm hte4 ?_
      rw [← hscr4_def]; subst_vars; fperm

/-- Framed FrameCalc WP soundness proof of `kissat_def_kitten_analyze` parameterized by
`Fr : Fa1Frame`. -/
private theorem kissat_def_kitten_analyze_wp_framed (Γ : Env) (Fr : Fa1Frame)
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" (defKittenAddTicksSpecWith Fr))
    (hAnaCl : Γ.Has "kissat_def_kitten_analyze_clause" (defKittenAnaClSpecWith Fr))
    (hBt : Γ.Has "kissat_def_kitten_backtrack" (fa1KittenBacktrackSpecWith Fr))
    (hMtf : Γ.Has "kissat_def_kitten_mtf" (defKittenMtfSpecWith Fr))
    (hWatch : Γ.Has "kissat_def_kitten_watch" (defKittenWatchSpecWith Fr))
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr)) :
    ∀ a m Q X, fa1KittenAnalyzeSpecWith Fr a m Q X →
      Func.wp Γ kissat_def_kitten_analyze_body a m Q X := by
  rintro ⟨hp, confl_cid, ⟨⟩⟩ m0 Q X ⟨h, scr0, R, hok, hFr, hm0, hK⟩
  have hmv_lo := fidK6BufOk_mv_lo hok; have hmv_hi' := fidK6BufOk_mv_hi hok
  have hfit := fidK6BufOk_fit hok; have hmin := fidK6BufOk_min_len hok
  have h4214 : 4214 < scr0.length := Nat.lt_of_lt_of_le (d_true rfl) hmin
  have h4192 : 4192 < scr0.length := Nat.lt_of_lt_of_le (d_true rfl) hmin
  let mv := scr0[4214]'h4214; let nv := scr0[4192]'h4192
  have hmv_eq : scr0[4214]?.getD 0#32 = mv := (scr_getElem_getD h4214).symm
  have hnv_eq : scr0[fkhNv]?.getD 0#32 = nv := (scr_getElem_getD h4192).symm
  have hmv_lo' : 256 ≤ mv.toNat := by unfold fkhMaxV at hmv_lo; rwa [hmv_eq] at hmv_lo
  have hmv_hi : mv.toNat ≤ 8192 := by unfold fkhMaxV at hmv_hi'; rwa [hmv_eq] at hmv_hi'
  have hlen_scr : 4224 + 47 * mv.toNat ≤ scr0.length := by
    unfold fkhMaxV at hfit; rw [hmv_eq] at hfit; exact Nat.le_trans (Nat.le_add_right _ _) hfit
  have hret_false : Q (false, ()) m0 := by
    obtain ⟨hp0, _⟩ := fidAnaInv_to_post_ok hok h4214 hmv_eq hmv_hi (fidAnaInv_refl _ _)
    exact anaPost_to_ret h4214 hmv_eq hok hp0 (fun hinv _ _ _ => ⟨hinv, dk6_origPres_refl scr0⟩)
      hm0 hK
  unfold Func.wp; rw [anaPrologueSub_eq]
  refine ana_prologue_wp hok h4214 h4192 hm0 hret_false ?_
  intro scr4 m4 hnv_le hk4 hscr4_eq hte4 hm4
  change nv.toNat ≤ mv.toNat at hnv_le; dsimp only
  have hbuf4 := fidAnaInv_bufOk hok h4214 hmv_eq hmv_hi hk4
  refine wp_call_of_spec _ _ (hAnaCl (hp, confl_cid, 4294967295#32, ()) m4 _ X
    ⟨h, scr4, R, hbuf4, by rw [hk4.1]; exact hFr, hm4, fun scra ma hla4 hfr_a' hpost_a hma => ?_⟩)
  have hmv_nat : scr0[4214]?.getD 0#32 = BitVec.ofNat 32 mv.toNat := by
    rw [hmv_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmva : (scr4[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
    unfold fkhMaxV; rw [hk4.2.2.2.2.2.1 4214 (d_true rfl) (d_true rfl), hmv_eq]
  have hka := fidAnaInv_of_ana_cl hk4 h4214 hmv_nat hmv_hi hla4 hfr_a'
  have hfr_a : ∀ idx < scr4.length, idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
      (idx < 4224 + 6 * mv.toNat ∨ 4224 + 9 * mv.toNat ≤ idx) →
      (idx < 4224 + 43 * mv.toNat ∨ 4224 + 45 * mv.toNat ≤ idx) → scra[idx]? = scr4[idx]? := by
    simpa only [hmva] using hfr_a'
  have hla := hka.1
  have h4195_lt : 4195 < scra.length := hla.symm ▸ Nat.lt_of_lt_of_le (d_true rfl) hmin
  have h4197_lt : 4197 < scra.length := hla.symm ▸ Nat.lt_of_lt_of_le (d_true rfl) hmin
  let clvl := scra[4195]'h4195_lt; let trail_end := scra[4197]'h4197_lt
  have hfit4 := fidK6BufOk_fit hbuf4; rw [hmva] at hfit4
  have hsem_a :
      AnaPre scr0 confl_cid → AnaResSem scr0 scra (scr0[fkhTrlEnd]?.getD 0#32).toNat :=
    fun hpre => ana_base_sem (mv := mv.toNat) hmva hmv_lo' hmv_hi hfit4 hbuf4 hscr4_eq hpre
      hfr_a hpost_a
  have hte_a : trail_end = scr0[fkhTrlEnd]?.getD 0#32 := by
    have h1 : scra[fkhTrlEnd]? = scr4[fkhTrlEnd]? := fr_hdr hfit4 hfr_a rfl
    dsimp only [trail_end]
    rw [← Option.some_inj, ← List.getElem?_eq_getElem h4197_lt]
    change scra[fkhTrlEnd]? = some (scr0[fkhTrlEnd]?.getD 0#32)
    rw [h1, hte4, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (d_true rfl) hmin), Option.getD_some]
  refine scr_imm_load_wp (n := 4195) rfl h4195_lt hma <|
    scr_imm_load_wp (n := 4197) rfl h4197_lt hma ?_
  refine wp_join_state1 (fun x : Val i32 => x)
    (fun max_b mb => max_b.toNat ≤ mv.toNat ∧
      (AnaPre scr0 confl_cid → max_b.toNat = (scr0[fkhTrlEnd]?.getD 0#32).toNat) ∧
      mb = ma) ?_ ?_
  · rintro J0 max_b m' ⟨hmax_le, hmax_sem, rfl⟩
    refine wp_join_state (ts := [i32, i32])
      (fun st : BitVec 32 × BitVec 32 × List (BitVec 32) => (st.1, st.2.1, ()))
      (fun st mc => FidAnaInv scr0 mv.toNat st.2.2 ∧
        (AnaPre scr0 confl_cid → AnaPostResSem scr0 st.2.2 st.2.1) ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2.2 ⋆ R) mc) ?_ ?_
    · rintro _ ⟨_, uip, scrc⟩ mc ⟨hkc, hsemc, hmc⟩
      exact fidAna_post_res_wp Γ Fr h hp R Q X scr0 scrc confl_cid nv uip mc
        hTicks hBt hMtf hWatch hAssign hFr hok h4214 hnv_le hnv_eq hkc hsemc hmc
        (fun ok scrd md hokd hpd hsemd hmd => anaPost_to_ret h4214 hmv_eq hokd hpd hsemd hmd hK)
    · intro J hJ
      refine wp_loop_group (ts := [i32])
        (fun rem st mc => ∃ scrc, FidAnaInv scr0 mv.toNat scrc ∧
          (AnaPre scr0 confl_cid → AnaResSem scr0 scrc st.1.toNat ∧
            scrc[fkhLvl]?.getD 0#32 = clvl) ∧
          st.1.toNat ≤ mv.toNat ∧ rem = st.1.toNat ∧
          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrc ⋆ R) mc)
        ?_ (fun L1 hL1 =>
          FC.Head.head_wp_jump rfl rfl (hL1 max_b.toNat (max_b, ()) m'
            ⟨scra, hka, fun hpre =>
              ⟨hmax_sem hpre ▸ hsem_a hpre, (scr_getElem_getD h4195_lt).symm⟩,
              hmax_le, rfl, hma⟩))
      rintro L1 rem1 ⟨i, ⟨⟩⟩ mc hL1 ⟨scrc, hkc, hsemc, hi_le, hrem1, hmc⟩
      subst hrem1
      have hlc := hkc.1
      have h4212_ltc : 4212 < scrc.length := hlc.symm ▸ Nat.lt_of_lt_of_le (d_true rfl) hmin
      have hmv_c : (scrc[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
        unfold fkhMaxV; rw [hkc.2.2.2.2.2.1 4214 (d_true rfl) (d_true rfl), hmv_eq]
      have hno_uip : AnaPre scr0 confl_cid → AnaPostResSem scr0 scrc 4294967295#32 := fun hpre => by
        obtain ⟨⟨hinv, horig, _⟩, _⟩ := hsemc hpre
        exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, horig, hinv.2.2.2.2.1,
          hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.1,
          hinv.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2.1,
          hinv.2.2.2.2.2.2.2.2.2.2.2.1, fun hne => absurd rfl hne⟩
      have hexit : wp Γ Q X (.jump J (Arg.var i, Arg.imm 4294967295, ())) mc :=
        FC.Head.head_wp_jump rfl rfl (hJ (i, 4294967295#32, scrc) mc ⟨hkc, hno_uip, hmc⟩)
      refine scr_imm_load_wp (n := 4212) rfl h4212_ltc hmc <|
        scr_jnz_ugt_imm (fun _ => ?_) (fun _ => hexit)
      refine scr_jnz_eq_imm (fun _ => hexit) (fun hc' => ?_)
      have hi_pos : 1 ≤ i.toNat := Nat.pos_of_ne_zero fun h0 => hc' (BitVec.eq_of_toNat_eq h0)
      have hi1 : (i - 1#32).toNat = i.toNat - 1 := scr_bv32_sub1 hi_pos
      have hi_step : i.toNat = (i - 1#32).toNat + 1 := hi1.symm ▸ (Nat.sub_add_cancel hi_pos).symm
      have hi_sub_lt : (i - 1#32).toNat < mv.toNat :=
        hi1 ▸ Nat.lt_of_lt_of_le (Nat.sub_lt hi_pos (d_true rfl)) hi_le
      have hana_lt : 4224 + 5 * mv.toNat + (i - 1#32).toNat < scrc.length :=
        hlc.symm ▸ k_rlen 5 1 (k_mul1 hi_sub_lt) hlen_scr rfl
      have hcap_lt := fidK6BufOk_len_lt hok
      refine FC.Head.head_wp_sub rfl rfl <|
        scr_off_load_wp (n := 4224 + 5 * mv.toNat + (i - 1#32).toNat)
          (scr_off_k_add_lt 5 (hlc ▸ hana_lt) hcap_lt (d_true rfl)) hana_lt hmc <|
        FC.Head.head_wp_lshr_imm (c := 1) rfl rfl ?_
      dsimp only
      let slit := scrc[4224 + 5 * mv.toNat + (i - 1#32).toNat]'hana_lt
      have hslit_gd : scrc[4224 + 5 * mv.toNat + (i - 1#32).toNat]?.getD 0#32 = slit :=
        (scr_getElem_getD hana_lt).symm
      refine wp_join_group (ts := [i32]) (AnaUipJoinInv h hp R scr0 mv confl_cid clvl i)
        (fun _ _ md hs => Exists.elim hs fun scrd hd => FC.Head.head_wp_jump rfl rfl
          (hL1 (i.toNat - 1) (i - 1#32, ()) md (Nat.sub_lt hi_pos (d_true rfl))
            ⟨scrd, hd.1, hd.2.1, hi1 ▸ Nat.le_trans (Nat.sub_le _ _) hi_le, hi1.symm, hd.2.2⟩))
        (fun J2 hJ2 => ?_)
      have hnv_c : scrc[fkhNv]?.getD 0#32 = nv := by
        unfold fkhNv; rw [hkc.2.1 4192 (d_true rfl)]; exact hnv_eq
      have hpv_eq : (slit >>> (1 : Nat)).toNat = slit.toNat / 2 := scr_bv32_lshr1_nat slit
      refine scr_jnz_ult (fun hpv_lt => ?_) (fun hpv_ge => FC.Head.head_wp_jump rfl rfl
        (hJ2 _ _ ⟨scrc, hkc, fun hpre => by
          obtain ⟨hs, hl⟩ := hsemc hpre
          refine ⟨ana_step_skip_sem hmv_c (hi_step ▸ hs) (fun h => ?_), hl⟩
          have hlt := h.1; rw [hslit_gd, hnv_c] at hlt
          exact absurd hlt (Nat.not_lt_of_ge (hpv_eq ▸ hpv_ge)), hmc⟩))
      change (slit >>> (1 : Nat)).toNat < nv.toNat at hpv_lt; rw [hpv_eq] at hpv_lt
      have hpv_mv := Nat.lt_of_lt_of_le hpv_lt hnv_le
      have hfl_lt : 4224 + 6 * mv.toNat + slit.toNat / 2 < scrc.length :=
        hlc.symm ▸ k_rlen 6 1 (k_mul1 hpv_mv) hlen_scr rfl
      have hlv_lt : 4224 + slit.toNat / 2 < scrc.length :=
        hlc.symm ▸ Nat.lt_of_lt_of_le (k_r0_lt 47 hpv_mv rfl) hlen_scr
      refine scr_off_load_wp (n := 4224 + 6 * mv.toNat + slit.toNat / 2)
        (by change (4224#32 + 6#32 * mv + (slit >>> (1 : Nat))).toNat = _
            rw [← hpv_eq]
            exact scr_off_k_add_lt 6 (hpv_eq.symm ▸ hlc ▸ hfl_lt) hcap_lt (d_true rfl))
        hfl_lt hmc <| scr_jnz_and_ne0 (fun hfl_nz => ?_) (fun hfl0 => FC.Head.head_wp_jump rfl rfl
          (hJ2 _ _ ⟨scrc, hkc, fun hpre => by
            obtain ⟨hs, hl⟩ := hsemc hpre
            refine ⟨ana_step_skip_sem hmv_c (hi_step ▸ hs) (fun h => ?_), hl⟩
            have hmk := h.2.1
            rw [hslit_gd, List.getElem?_eq_getElem hfl_lt, Option.getD_some] at hmk
            exact hmk hfl0, hmc⟩))
      refine scr_imm_off_load_wp (n := 4224 + slit.toNat / 2)
        (by change (4224#32 + (slit >>> (1 : Nat))).toNat = _
            rw [← hpv_eq]; exact scr_off0_add (hpv_eq.symm ▸ Nat.lt_of_lt_of_le hpv_mv
              (Nat.le_trans hmv_hi (d_true rfl)))) hlv_lt hmc <|
        scr_jnz_eq (fun hlv_eq => ?_) (fun hlv_ne => FC.Head.head_wp_jump rfl rfl
          (hJ2 _ _ ⟨scrc, hkc, fun hpre => by
            obtain ⟨hs, hl⟩ := hsemc hpre
            refine ⟨ana_step_skip_sem hmv_c (hi_step ▸ hs) (fun h => ?_), hl⟩
            have hlv := h.2.2
            rw [hslit_gd, hl, List.getElem?_eq_getElem hlv_lt, Option.getD_some] at hlv
            exact hlv_ne (BitVec.eq_of_toNat_eq hlv), hmc⟩))
      refine scr_ptr_wp (n := 4212) rfl <| scr_imm_load_wp (n := 4212) rfl h4212_ltc hmc <|
        FC.Head.head_wp_sub rfl rfl <| scr_store_at_wp (n := 4212) h4212_ltc hmc fun md hmd => ?_
      let scrd := scrc.set 4212 (scrc[4212]'h4212_ltc - 1#32)
      have hkd : FidAnaInv scr0 mv.toNat scrd :=
        fidAnaInv_eq_set rfl (Or.inr (Or.inr (Or.inl rfl))) hkc
      have hopen_gd : scrc[fkhOpen]?.getD 0#32 = scrc[4212]'h4212_ltc :=
        (scr_getElem_getD h4212_ltc).symm
      have hfl_nz' : (scrc[4224 + 6 * mv.toNat + slit.toNat / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 := by
        rw [List.getElem?_eq_getElem hfl_lt, Option.getD_some]; exact hfl_nz
      have hlv_eq' : scrc[4224 + slit.toNat / 2]?.getD 0#32 = clvl := by
        rw [List.getElem?_eq_getElem hlv_lt, Option.getD_some]; exact hlv_eq
      have hlen_scrc : 4224 + 47 * mv.toNat ≤ scrc.length := hlc.symm ▸ hlen_scr
      have h4212_ltd : 4212 < scrd.length := scr_len_set_lt h4212_ltc
      refine scr_imm_load_wp (n := 4212) rfl h4212_ltd hmd <| scr_jnz_eq_imm
        (fun hopen0 => FC.Head.head_wp_xor rfl rfl <| FC.Head.head_wp_jump rfl rfl
          (hJ (i - 1#32, slit ^^^ 1#32, scrd) md ⟨hkd, fun hpre => by
            obtain ⟨hs, hl⟩ := hsemc hpre
            have h0 : scrc[4212]'h4212_ltc - 1#32 = 0#32 := by
              dsimp only [scrd] at hopen0; rwa [List.getElem_set_self] at hopen0
            exact ana_break_step hmv_c hmv_lo' hlen_scrc hnv_c hopen_gd hslit_gd hpv_lt hfl_nz'
              hlv_eq' (hi_step ▸ hs) hl (Or.inl h0), hmd⟩))
        (fun _ => ?_)
      have hrsn_lt : 4224 + mv.toNat + slit.toNat / 2 < scrd.length :=
        scr_len_set_lt (hlc.symm ▸ Nat.lt_of_lt_of_le (k_r1_lt 47 hpv_mv rfl) hlen_scr)
      refine scr_off_load_wp (n := 4224 + mv.toNat + slit.toNat / 2)
        (by change (4224#32 + mv + (slit >>> (1 : Nat))).toNat = _
            rw [← hpv_eq]; exact scr_off1_add hmv_hi (hpv_eq.symm ▸ Nat.lt_of_lt_of_le hpv_mv
              (Nat.le_trans hmv_hi (d_true rfl)))) hrsn_lt hmd <|
        scr_jnz_eq_imm
          (fun hrsn_inv => FC.Head.head_wp_xor rfl rfl <| FC.Head.head_wp_jump rfl rfl
            (hJ (i - 1#32, slit ^^^ 1#32, scrd) md ⟨hkd, fun hpre => by
              obtain ⟨hs, hl⟩ := hsemc hpre
              exact ana_break_step hmv_c hmv_lo' hlen_scrc hnv_c hopen_gd hslit_gd hpv_lt hfl_nz'
                hlv_eq' (hi_step ▸ hs) hl (Or.inr (by
                  rw [List.getElem?_eq_getElem hrsn_lt, Option.getD_some]; exact hrsn_inv)), hmd⟩))
          (fun hrsn_ne => fidAna_call_ana_cl hAnaCl hFr hok h4214 hmv_eq hmv_hi hmd hkd
            fun scre me hke hfr_e hpost_e hme => FC.Head.head_wp_jump rfl rfl
              (hJ2 _ _ ⟨scre, hke, fun hpre => by
                obtain ⟨hs, hl⟩ := hsemc hpre
                exact ana_call_step hmv_c hmv_lo' (fidAnaInv_bufOk hok h4214 hmv_eq hmv_hi hkd)
                  hnv_c hopen_gd hslit_gd hpv_lt hfl_nz' hlv_eq'
                  (scr_getElem_getD hrsn_lt).symm hrsn_ne (hi_step ▸ hs) hl hfr_e hpost_e, hme⟩))
  · intro J0 hJ0
    exact scr_jnz_ugt
      (fun hgt => FC.Head.head_wp_jump rfl rfl (hJ0 mv ma ⟨Nat.le_refl _, fun hpre => by
        have hte_le := hpre.1.2.2.2.2.1.1; have hnv_0 := hpre.1.2.1.1
        unfold fkhMaxV at hnv_0; rw [hmv_eq] at hnv_0
        change mv.toNat < trail_end.toNat at hgt; rw [hte_a] at hgt
        exact absurd hgt (Nat.not_lt_of_ge (Nat.le_trans hte_le hnv_0)), rfl⟩))
      (fun hle => FC.Head.head_wp_jump rfl rfl (hJ0 trail_end ma ⟨hle, fun _ => by
        change trail_end.toNat = _; rw [hte_a], rfl⟩))

/-- FrameCalc WP soundness proof of `kissat_def_kitten_analyze` against `defKittenAnalyzeSpec`. -/
public theorem kissat_def_kitten_analyze_wp (Γ : Env)
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" defKittenAddTicksSpec)
    (hAnaCl : Γ.Has "kissat_def_kitten_analyze_clause" defKittenAnalyzeClauseSpec)
    (hBt : Γ.Has "kissat_def_kitten_backtrack" defKittenBacktrackSpec)
    (hMtf : Γ.Has "kissat_def_kitten_mtf" defKittenMtfSpec)
    (hWatch : Γ.Has "kissat_def_kitten_watch" defKittenWatchSpec)
    (hAssign : Γ.Has "kissat_def_kitten_assign" defKittenAssignSpec) :
    ∀ a m Q X, defKittenAnalyzeSpec a m Q X →
      Func.wp Γ kissat_def_kitten_analyze_body a m Q X :=
  fun a m Q X hs =>
    kissat_def_kitten_analyze_wp_framed Γ (fun _ _ _ _ => True)
      (fun a m Q X hs => by
        rcases hs with ⟨h, scr, R, hok, _, hm, hQ⟩; exact hTicks a m Q X ⟨h, scr, R, hok, hm, hQ⟩)
      (fun a m Q X hs => by
        rcases hs with ⟨h, scr, R, hok, _, hm, hQ⟩; exact hAnaCl a m Q X ⟨h, scr, R, hok, hm, hQ⟩)
      (fun a m Q X hs => by
        rcases hs with ⟨h, scr, R, hok, _, hm, hQ⟩; exact hBt a m Q X ⟨h, scr, R, hok, hm, hQ⟩)
      (fun a m Q X hs => by
        rcases hs with ⟨h, scr, R, hok, _, hm, hQ⟩; exact hMtf a m Q X ⟨h, scr, R, hok, hm, hQ⟩)
      (fun a m Q X hs => by
        rcases hs with ⟨h, scr, R, hok, _, hm, hQ⟩; exact hWatch a m Q X ⟨h, scr, R, hok, hm, hQ⟩)
      (fun a m Q X hs => by
        rcases hs with ⟨h, scr, R, hok, _, hm, hQ⟩
        exact hAssign a m Q X ⟨h, scr, R, hok, hm, fun scr' m' h1 h2 _ h3 hm' =>
          hQ scr' m' h1 h2 h3 hm'⟩)
      a m Q X (defKittenAnalyzeSpec_le_with a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Definition
