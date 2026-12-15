/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1AnalyzeHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1PropHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb

/-!
# Helpers for `kissat_def_kitten_analyze` — Part 2 (`Proofs.Definition.Fa1AnalyzePost`)

Provides `fidAnaPostResExpr` and `fidAna_post_res_wp` (`D7c` + `D7e` + `DefK6AnaPost`)
over `(Eq (h.At hp) ⋆ array scr ⋆ R)` using `KittenScrOff` direct steps.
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
private theorem n_div2_lt {l n : Nat} (h : l < 2 * n) : l / 2 < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm 2 n ▸ h)
private theorem n_succ_u32 {a mv : Nat} (ha : a < mv) (hmv : mv ≤ 8192) : a + 1 < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le ha hmv)) (d_true rfl)
private theorem k_hdr_lt {i mv len : Nat} (hb : 4224 + 47 * mv ≤ len)
    (hi : decide (i < 4224) = true) : i < len :=
  Nat.lt_of_lt_of_le (d_true hi) (Nat.le_trans (Nat.le_add_right _ _) hb)
private theorem k_hdr_ne0 {i a : Nat} (hi : decide (i < 4224) = true) : i ≠ 4224 + a :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (d_true hi) (Nat.le_add_right _ _))
private theorem k_hdr_ne {i a b : Nat} (hi : decide (i < 4224) = true) : i ≠ 4224 + a + b :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (d_true hi) scr_ge4224)
private theorem k_ble (k1 k2 : Nat) {mv : Nat} (hk : decide (k1 ≤ k2) = true) :
    4224 + k1 * mv ≤ 4224 + k2 * mv :=
  Nat.add_le_add_left (Nat.mul_le_mul_right mv (d_true hk)) 4224
private theorem k_rge (k1 k2 : Nat) {mv x : Nat} (hk : decide (k1 ≤ k2) = true) :
    4224 + k1 * mv ≤ 4224 + k2 * mv + x := Nat.le_trans (k_ble k1 k2 hk) (Nat.le_add_right _ _)
private theorem k_rlt (k1 k2 : Nat) {mv x : Nat} (hx : x < mv)
    (hk : decide (k1 + 1 ≤ k2) = true) : 4224 + k1 * mv + x < 4224 + k2 * mv := by
  have h1 : (k1 + 1) * mv ≤ k2 * mv := Nat.mul_le_mul_right mv (d_true hk)
  rw [Nat.add_mul, Nat.one_mul] at h1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _)
    (Nat.add_assoc 4224 (k1 * mv) mv ▸ Nat.add_le_add_left h1 4224)
private theorem k_rlen (k : Nat) {mv x len : Nat} (hx : x < mv) (hb : 4224 + 47 * mv ≤ len)
    (hk : decide (k + 1 ≤ 47) = true) : 4224 + k * mv + x < len :=
  Nat.lt_of_lt_of_le (k_rlt k 47 hx hk) hb
private theorem k_roff (k : Nat) {mv x : BitVec 32} (hx : x.toNat < mv.toNat)
    (hmv : mv.toNat ≤ 8192) (h1 : decide (4224 + (k + 1) * 8192 < 2 ^ 32) = true)
    (h2 : decide (k < 2 ^ 32) = true) :
    (4224#32 + BitVec.ofNat 32 k * mv + x).toNat = 4224 + k * mv.toNat + x.toNat :=
  scr_off_k_add k (Nat.lt_of_lt_of_le (k_rlt k (k + 1) hx (by simp))
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hmv) _)
      (Nat.le_of_lt (d_true h1)))) (d_true h2)
private theorem k_r0 (k2 : Nat) {mv x : Nat} (hx : x < mv) (hk : decide (1 ≤ k2) = true) :
    4224 + x < 4224 + k2 * mv := by
  have h := k_rlt 0 k2 hx hk; rwa [Nat.zero_mul, Nat.add_zero] at h
private theorem k_r1 (k2 : Nat) {mv x : Nat} (hx : x < mv) (hk : decide (2 ≤ k2) = true) :
    4224 + mv + x < 4224 + k2 * mv := by have h := k_rlt 1 k2 hx hk; rwa [Nat.one_mul] at h
private theorem k_rne (k1 k2 : Nat) {mv x y : Nat} (hx : x < mv)
    (hk : decide (k1 + 1 ≤ k2) = true) : 4224 + k1 * mv + x ≠ 4224 + k2 * mv + y :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_rlt k1 k2 hx hk) (Nat.le_add_right _ _))
private theorem k_same_ne {a x y : Nat} (h : x ≠ y) : a + x ≠ a + y :=
  fun heq => h (Nat.add_left_cancel heq)
private theorem k_in_r (k : Nat) {mv x : Nat} (hx : x < mv) :
    4224 + k * mv ≤ 4224 + k * mv + x ∧ 4224 + k * mv + x < 4224 + (k + 1) * mv :=
  ⟨Nat.le_add_right _ _, k_rlt k (k + 1) hx (by simp)⟩
private theorem aux_ne_hdr {mv idx i : Nat}
    (hidx : idx = 4204 ∨ (4224 + 6 * mv ≤ idx ∧ idx < 4224 + 7 * mv) ∨
      (4224 + 8 * mv ≤ idx ∧ idx < 4224 + 9 * mv))
    (hi : decide (i < 4224) = true) (h4 : decide (i ≠ 4204) = true) : i ≠ idx := by
  rcases hidx with rfl | ⟨hlo, _⟩ | ⟨hlo, _⟩
  · exact d_true h4
  · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (d_true hi) (Nat.le_trans (Nat.le_add_right _ _) hlo))
  · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (d_true hi) (Nat.le_trans (Nat.le_add_right _ _) hlo))
private theorem aux_ne_lt6 {mv idx j : Nat}
    (hidx : idx = 4204 ∨ (4224 + 6 * mv ≤ idx ∧ idx < 4224 + 7 * mv) ∨
      (4224 + 8 * mv ≤ idx ∧ idx < 4224 + 9 * mv))
    (hge : 4224 ≤ j) (hlt : j < 4224 + 6 * mv) : j ≠ idx := by
  rcases hidx with rfl | ⟨hlo, _⟩ | ⟨hlo, _⟩
  · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (d_true rfl) hge)
  · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hlo)
  · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt (Nat.le_trans (k_ble 6 8 rfl) hlo))
private theorem aux_ne_ge9 {mv idx j : Nat}
    (hidx : idx = 4204 ∨ (4224 + 6 * mv ≤ idx ∧ idx < 4224 + 7 * mv) ∨
      (4224 + 8 * mv ≤ idx ∧ idx < 4224 + 9 * mv))
    (hge : 4224 + 9 * mv ≤ j) : j ≠ idx := by
  rcases hidx with rfl | ⟨_, hhi⟩ | ⟨_, hhi⟩
  · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (d_true rfl) (Nat.le_trans (Nat.le_add_right _ _) hge))
  · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hhi (Nat.le_trans (k_ble 7 9 rfl) hge))
  · exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hhi hge)

/-! ## 1. Pure Semantic Preservation Helpers -/

private theorem bv32_clear_bit2 (x : BitVec 32) : (x &&& ~~~2#32) &&& 2#32 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.true_and]; cases x.getLsbD i <;> cases (2#32 : BitVec 32).getLsbD i <;> rfl

/-- Generic preservation of `DefK6ClausesOk`, `DefK6UnitsOk`, `DefK6WatchesOk`, `DefK6TrailOk`,
and `DefK6OrigPres` across a single `scr.set idx v` in the flags (`6*mv..7*mv`), `o_kl`
(`8*mv..9*mv`), or `fkhTicks` (`4204`) region. -/
private theorem dk6_core_of_set_aux {scr0 scr : List (BitVec 32)} {mv idx : Nat} {v : BitVec 32}
    (hmv : (scr[fkhMaxV]?.getD 0#32).toNat = mv) (_hmv_lo : 256 ≤ mv)
    (hidx : idx = 4204 ∨ (4224 + 6 * mv ≤ idx ∧ idx < 4224 + 7 * mv) ∨
      (4224 + 8 * mv ≤ idx ∧ idx < 4224 + 9 * mv))
    (hcl : DefK6ClausesOk scr) (hu : DefK6UnitsOk scr)
    (hw : DefK6WatchesOk scr) (htr : DefK6TrailOk scr) (horig : DefK6OrigPres scr0 scr) :
    let scr' := scr.set idx v
    DefK6ClausesOk scr' ∧ DefK6UnitsOk scr' ∧ DefK6WatchesOk scr' ∧
    DefK6TrailOk scr' ∧ DefK6OrigPres scr0 scr' := by
  intro scr'
  have hne : ∀ j, j ≠ idx → scr'[j]? = scr[j]? := fun _ h => List.getElem?_set_ne h.symm
  have hhd := fun i h1 h2 => hne i (aux_ne_hdr hidx h1 h2)
  have hnv_le : (scr[fkhNv]?.getD 0#32).toNat ≤ mv := hmv ▸ hcl.1
  have hte_le := Nat.le_trans htr.1 hnv_le
  have hmv' := hhd fkhMaxV rfl rfl; have hnv' := hhd fkhNv rfl rfl
  have hnc' := hhd fkhNc rfl rfl; have honc' := hhd fkhOrigNc rfl rfl
  have hcl_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat,
      scr'[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr[4224 + 29 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr'[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr[4224 + 33 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scr'[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? =
        scr[4224 + 37 * (scr[fkhMaxV]?.getD 0#32).toNat + c]? := fun _ _ => by
    rw [hmv]; exact ⟨hne _ (aux_ne_ge9 hidx (k_rge 9 29 rfl)),
      hne _ (aux_ne_ge9 hidx (k_rge 9 33 rfl)), hne _ (aux_ne_ge9 hidx (k_rge 9 37 rfl))⟩
  have hsz_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat, dk6Sz scr' c = dk6Sz scr c := fun c hc => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv', (hcl_eq c hc).2.1]
  have hlit_eq : ∀ c < (scr[fkhNc]?.getD 0#32).toNat, ∀ k,
      dk6Lit scr' c k = dk6Lit scr c k := fun c hc k => by
    dsimp only [dk6Lit, dk6Off]; rw [hmv', (hcl_eq c hc).1, hmv]
    rw [hne _ (aux_ne_ge9 hidx (Nat.le_trans (k_rge 9 47 rfl) (Nat.le_add_right _ _)))]
  rcases hw with ⟨chs, hch⟩
  refine ⟨dk6_clauses_congr hmv' hnv' hnc' honc' (hne fkhAlen (aux_ne_hdr hidx rfl rfl)) hcl_eq
      (fun k _ => by rw [hmv]; exact hne _ (aux_ne_ge9 hidx (k_rge 9 47 rfl))) hcl,
    dk6_units_congr hmv' (by rw [hnc']; exact Nat.le_refl _)
      (hne fkhNunits (aux_ne_hdr hidx rfl rfl))
      (fun u _ => by rw [hmv]; exact hne _ (aux_ne_ge9 hidx (k_rge 9 41 rfl)))
      (fun c hc => by rw [(hcl_eq c hc).2.1]) hu,
    ⟨chs, dk6_watches_congr hmv' hnv' (by rw [hnc']; exact Nat.le_refl _)
      (fun _ _ => by rw [hmv]; exact ⟨hne _ (aux_ne_ge9 hidx (k_rge 9 11 rfl)),
        hne _ (aux_ne_ge9 hidx (k_rge 9 45 rfl))⟩)
      (fun _ _ => by rw [hmv]; exact ⟨hne _ (aux_ne_ge9 hidx (k_rge 9 13 rfl)),
        hne _ (aux_ne_ge9 hidx (k_rge 9 21 rfl))⟩)
      (fun c hc => ⟨hsz_eq c hc, fun _ => ⟨hlit_eq c hc 0, hlit_eq c hc 1⟩⟩) hch⟩,
    dk6_trail_congr hmv' hnv' (by rw [hnc']; exact Nat.le_refl _)
      (hne fkhLvl (aux_ne_hdr hidx rfl rfl)) (hne fkhTrlEnd (aux_ne_hdr hidx rfl rfl))
      (hne fkhIncons (aux_ne_hdr hidx rfl rfl))
      (fun v hv => by
        rw [hmv]; have hv_m := Nat.lt_of_lt_of_le hv hnv_le
        exact ⟨hne _ (aux_ne_lt6 hidx (Nat.le_add_right _ _) (k_r0 6 hv_m rfl)),
          hne _ (aux_ne_lt6 hidx scr_ge4224 (k_r1 6 hv_m rfl))⟩)
      (fun i hi => by
        rw [hmv]; exact hne _ (aux_ne_lt6 hidx scr_ge4224
          (k_rlt 5 6 (Nat.lt_of_lt_of_le hi hte_le) rfl)))
      (fun _ _ => by rw [hmv]; exact hne _ (aux_ne_ge9 hidx (k_rge 9 9 rfl)))
      (fun c hc => ⟨hsz_eq c hc, fun j hj => ⟨j, hj, hlit_eq c hc j⟩,
        fun l h => Exists.elim h fun m hm =>
          ⟨m, by rw [hsz_eq c hc]; exact hm.1, by rw [hlit_eq c hc m]; exact hm.2⟩⟩)
      htr,
    dk6_origPres_trans horig ⟨honc', hmv', fun c hc => by
      have hc_nc := Nat.lt_of_lt_of_le hc hcl.2.1
      exact ⟨by dsimp only [dk6Aux]; rw [hmv', (hcl_eq c hc_nc).2.2], hsz_eq c hc_nc,
        fun k hk => ⟨k, by rw [hsz_eq c hc_nc]; exact hk, hlit_eq c hc_nc k⟩⟩⟩⟩

private theorem dk6_inv_of_set_kl {scr0 scr : List (BitVec 32)} {mv idx : Nat} {v : BitVec 32}
    (hmv : (scr[fkhMaxV]?.getD 0#32).toNat = mv) (hmv_lo : 256 ≤ mv)
    (hidx : 4224 + 8 * mv ≤ idx ∧ idx < 4224 + 9 * mv)
    (hbuf' : FidK6BufOk (scr.set idx v)) (hinv : DefK6Inv scr) (horig : DefK6OrigPres scr0 scr) :
    DefK6Inv (scr.set idx v) ∧ DefK6OrigPres scr0 (scr.set idx v) := by
  have hc := dk6_core_of_set_aux (v := v) hmv hmv_lo (Or.inr (Or.inr hidx))
    hinv.2.1 hinv.2.2.1 hinv.2.2.2.1 hinv.2.2.2.2.1 horig
  have hfl : DefK6FlagsClean (scr.set idx v) := dk6_flagsClean_congr
    (List.getElem?_set_ne (aux_ne_hdr (Or.inr (Or.inr hidx)) rfl rfl).symm)
    (List.getElem?_set_ne (aux_ne_hdr (Or.inr (Or.inr hidx)) rfl rfl).symm)
    (fun w hw => by
      rw [hmv, List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le
        (k_rlt 6 8 (Nat.lt_of_lt_of_le hw (hmv ▸ hinv.2.1.1)) rfl) hidx.1))])
    hinv.2.2.2.2.2
  exact ⟨⟨hbuf', hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hfl⟩, hc.2.2.2.2⟩

private theorem dk6_sat_of_set_aux {scr : List (BitVec 32)} {mv idx c : Nat} {v : BitVec 32}
    {β : Nat → Bool} (hmv : (scr[fkhMaxV]?.getD 0#32).toNat = mv) (_hmv_lo : 256 ≤ mv)
    (hidx : idx = 4204 ∨ (4224 + 6 * mv ≤ idx ∧ idx < 4224 + 7 * mv) ∨
      (4224 + 8 * mv ≤ idx ∧ idx < 4224 + 9 * mv)) :
    dk6Sat β (scr.set idx v) c ↔ dk6Sat β scr c := by
  have hne : ∀ j, j ≠ idx → (scr.set idx v)[j]? = scr[j]? := fun _ h => List.getElem?_set_ne h.symm
  have hmv' : (scr.set idx v)[fkhMaxV]? = scr[fkhMaxV]? := hne fkhMaxV (aux_ne_hdr hidx rfl rfl)
  have hsz : dk6Sz (scr.set idx v) c = dk6Sz scr c := by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv', hmv, hne _ (aux_ne_ge9 hidx (k_rge 9 33 rfl))]
  have hlit : ∀ k, dk6Lit (scr.set idx v) c k = dk6Lit scr c k := fun k => by
    dsimp only [dk6Lit, dk6Off]
    rw [hmv', hmv, hne _ (aux_ne_ge9 hidx (k_rge 9 29 rfl)),
      hne _ (aux_ne_ge9 hidx (Nat.le_trans (k_rge 9 47 rfl) (Nat.le_add_right _ _)))]
  dsimp only [dk6Sat]; simp only [hsz, hlit]

private theorem dk6_ready_of_mtf {scr0 scra scrb : List (BitVec 32)}
    {mv uip jlvl nkl nres : BitVec 32} (hok_b : FidK6BufOk scrb) (hlb : scrb.length = scra.length)
    (hmv : scra[fkhMaxV]?.getD 0#32 = mv) (_hmv_lo : 256 ≤ mv.toNat)
    (hfr : ∀ idx < scra.length,
      (idx < 4200 ∨ idx = 4202 ∨ (4204 ≤ idx ∧ idx < 4224 + 2 * mv.toNat) ∨
        4224 + 5 * mv.toNat ≤ idx) → scrb[idx]? = scra[idx]?)
    (hready : AnaReadySem scr0 scra uip jlvl nkl nres) :
    AnaReadySem scr0 scrb uip jlvl nkl nres := by
  rcases hready with ⟨hinva, horiga, huip_lt, hjlvl_lt, huip_lvl, hjlvl_ex, hkl0, hkl_lt,
    hkl_bt, hres_lt, hent⟩
  have hfit := fidK6BufOk_fit hinva.1; rw [hmv] at hfit
  have hbge : 4224 + 47 * mv.toNat ≤ scra.length := Nat.le_trans (Nat.le_add_right _ _) hfit
  have hnv_le := hinva.2.1.1; rw [hmv] at hnv_le
  have hhdr_lt : ∀ i, decide (i < 4200) = true → scrb[i]? = scra[i]? := fun i hi =>
    hfr i (k_hdr_lt hbge (decide_eq_true (Nat.lt_of_lt_of_le (d_true hi) (d_true rfl))))
      (Or.inl (d_true hi))
  have hhdr_mid : ∀ i, decide (4204 ≤ i ∧ i < 4224) = true → scrb[i]? = scra[i]? := fun i hi =>
    hfr i (k_hdr_lt hbge (decide_eq_true (d_true hi).2)) (Or.inr (Or.inr (Or.inl ⟨(d_true hi).1,
      Nat.lt_of_lt_of_le (d_true hi).2 (Nat.le_add_right _ _)⟩)))
  have hmv_b := hhdr_mid fkhMaxV rfl; have hnv_b := hhdr_lt fkhNv rfl
  have hnc_b := hhdr_lt fkhNc rfl; have honc_b := hhdr_lt fkhOrigNc rfl
  have hlvl_b := hhdr_lt fkhLvl rfl; have hte_b := hhdr_lt fkhTrlEnd rfl
  have hge5 : ∀ idx, 4224 + 5 * mv.toNat ≤ idx → scrb[idx]? = scra[idx]? := fun idx hge => by
    rcases Nat.lt_or_ge idx scra.length with hlt | hlt
    · exact hfr idx hlt (Or.inr (Or.inr (Or.inr hge)))
    · rw [List.getElem?_eq_none (hlb.symm ▸ hlt), List.getElem?_eq_none hlt]
  have hlv : ∀ v < mv.toNat, scrb[4224 + v]? = scra[4224 + v]? := fun v hv =>
    hfr (4224 + v) (Nat.lt_of_lt_of_le (k_r0 47 hv rfl) hbge)
      (Or.inr (Or.inr (Or.inl ⟨Nat.le_trans (d_true rfl) (Nat.le_add_right _ _), k_r0 2 hv rfl⟩)))
  have hcl_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat,
      scrb[4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? =
        scra[4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scrb[4224 + 33 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? =
        scra[4224 + 33 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? ∧
      scrb[4224 + 37 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? =
        scra[4224 + 37 * (scra[fkhMaxV]?.getD 0#32).toNat + c]? := fun _ _ => by
    rw [hmv]; exact ⟨hge5 _ (k_rge 5 29 rfl), hge5 _ (k_rge 5 33 rfl), hge5 _ (k_rge 5 37 rfl)⟩
  have har_eq : ∀ k < (scra[fkhAlen]?.getD 0#32).toNat,
      scrb[4224 + 47 * (scra[fkhMaxV]?.getD 0#32).toNat + k]? =
        scra[4224 + 47 * (scra[fkhMaxV]?.getD 0#32).toNat + k]? := fun _ _ => by
    rw [hmv]; exact hge5 _ (k_rge 5 47 rfl)
  have hsz_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, dk6Sz scrb c = dk6Sz scra c := fun c hc => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv_b, (hcl_eq c hc).2.1]
  have hlit_eq : ∀ c < (scra[fkhNc]?.getD 0#32).toNat, ∀ k < dk6Sz scra c,
      dk6Lit scrb c k = dk6Lit scra c k := fun c hc k hk => by
    dsimp only [dk6Lit, dk6Off]; rw [hmv_b, (hcl_eq c hc).1]
    have hend := (hinva.2.1.2.2.1 c hc).1; unfold dk6End dk6Off at hend
    have hlt : (scra[4224 + 29 * (scra[fkhMaxV]?.getD 0#32).toNat + c]?.getD 0#32).toNat + k <
        (scra[fkhAlen]?.getD 0#32).toNat := by
      split at hend
      · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _)
          (Nat.le_trans (Nat.le_add_right _ _) hend)
      · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) hend
    have h1 := har_eq _ hlt; rw [← Nat.add_assoc] at h1; rw [h1]
  rcases hinva.2.2.2.1 with ⟨chs, hch⟩
  refine ⟨⟨hok_b,
      dk6_clauses_congr hmv_b hnv_b hnc_b honc_b (hhdr_mid fkhAlen rfl) hcl_eq har_eq hinva.2.1,
      dk6_units_congr hmv_b (by rw [hnc_b]; exact Nat.le_refl _) (hhdr_mid fkhNunits rfl)
        (fun _ _ => by rw [hmv]; exact hge5 _ (k_rge 5 41 rfl))
        (fun c hc => by rw [(hcl_eq c hc).2.1]) hinva.2.2.1,
      ⟨chs, dk6_watches_congr hmv_b hnv_b (by rw [hnc_b]; exact Nat.le_refl _)
        (fun _ _ => by rw [hmv]; exact ⟨hge5 _ (k_rge 5 11 rfl), hge5 _ (k_rge 5 45 rfl)⟩)
        (fun _ _ => by rw [hmv]; exact ⟨hge5 _ (k_rge 5 13 rfl), hge5 _ (k_rge 5 21 rfl)⟩)
        (fun c hc => ⟨hsz_eq c hc, fun hge =>
          ⟨hlit_eq c hc 0 (Nat.lt_of_lt_of_le (d_true rfl) hge),
           hlit_eq c hc 1 (Nat.lt_of_lt_of_le (d_true rfl) hge)⟩⟩) hch⟩,
      dk6_trail_congr hmv_b hnv_b (by rw [hnc_b]; exact Nat.le_refl _)
        hlvl_b hte_b (hhdr_lt fkhIncons rfl)
        (fun v hv => by
          rw [hmv]; have hv_m := Nat.lt_of_lt_of_le hv hnv_le
          exact ⟨hlv v hv_m, hfr (4224 + mv.toNat + v) (Nat.lt_of_lt_of_le (k_r1 47 hv_m rfl) hbge)
            (Or.inr (Or.inr (Or.inl ⟨Nat.le_trans (d_true rfl) scr_ge4224, k_r1 2 hv_m rfl⟩)))⟩)
        (fun _ _ => by rw [hmv]; exact hge5 _ (k_rge 5 5 rfl))
        (fun _ _ => by rw [hmv]; exact hge5 _ (k_rge 5 9 rfl))
        (fun c hc => ⟨hsz_eq c hc, fun j hj => ⟨j, hj, hlit_eq c hc j hj⟩,
          fun l h => Exists.elim h fun m hm =>
            ⟨m, by rw [hsz_eq c hc]; exact hm.1, by rw [hlit_eq c hc m hm.1]; exact hm.2⟩⟩)
        hinva.2.2.2.2.1,
      dk6_flagsClean_congr hmv_b hnv_b
        (fun _ _ => by rw [hmv, hge5 _ (k_rge 5 6 rfl)]) hinva.2.2.2.2.2⟩,
    dk6_origPres_trans horiga ⟨honc_b, hmv_b, fun c hc => by
      have hc_nc := Nat.lt_of_lt_of_le hc hinva.2.1.2.1
      exact ⟨by dsimp only [dk6Aux]; rw [hmv_b, (hcl_eq c hc_nc).2.2], hsz_eq c hc_nc,
        fun k hk => ⟨k, by rw [hsz_eq c hc_nc]; exact hk, hlit_eq c hc_nc k hk⟩⟩⟩,
    by rw [hnv_b]; exact huip_lt, by rw [hlvl_b]; exact hjlvl_lt,
    by rw [hlvl_b, hlv _ (Nat.lt_of_lt_of_le (n_div2_lt huip_lt) hnv_le)]; exact huip_lvl, ?_,
    by rw [hmv_b, hmv, hge5 (4224 + 8 * mv.toNat) (k_ble 5 8 rfl)]; simpa only [hmv] using hkl0,
    fun k hk => by
      rw [hmv_b, hmv, hnv_b, hge5 _ (k_rge 5 8 rfl)]; simpa only [hmv] using hkl_lt k hk,
    fun k hk1 hk2 => ?_,
    fun r hr => by
      rw [hmv_b, hmv, hnc_b, hge5 _ (k_rge 5 43 rfl)]; simpa only [hmv] using hres_lt r hr,
    fun β hβ => ?_⟩
  · rcases hjlvl_ex with rfl | ⟨ti, hti, htl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨ti, by rw [hte_b]; exact hti, ?_⟩
      have hti_lt : (scra[4224 + 5 * mv.toNat + ti]?.getD 0#32).toNat <
          2 * (scra[fkhNv]?.getD 0#32).toNat := by
        have := (hinva.2.2.2.2.1.2.2.2.2.2.1 ti hti).1; rwa [hmv] at this
      rw [hmv_b, hmv, hge5 _ (k_rge 5 5 rfl), hlv _ (Nat.lt_of_lt_of_le (n_div2_lt hti_lt) hnv_le)]
      simpa only [hmv] using htl
  · rw [hmv_b, hmv, hge5 _ (k_rge 5 8 rfl)]
    have hkl_v := hkl_lt k hk2; rw [hmv] at hkl_v
    have ⟨hlvl_k, j, hj, htrl_j⟩ := hkl_bt k hk1 hk2; rw [hmv] at hlvl_k htrl_j
    exact ⟨by rw [hlv _ (Nat.lt_of_lt_of_le (n_div2_lt hkl_v) hnv_le)]; exact hlvl_k,
      j, by rw [hte_b]; exact hj, by rw [hge5 _ (k_rge 5 5 rfl)]; exact htrl_j⟩
  · have hβ' : ∀ r < nres.toNat,
        dk6Sat β scra
          (scra[4224 + 43 * (scra[fkhMaxV]?.getD 0#32).toNat + r]?.getD 0#32).toNat := by
      intro r hr; have h1 := hβ r hr; rw [hmv_b, hmv, hge5 _ (k_rge 5 43 rfl)] at h1
      have hc_lt := hres_lt r hr; rw [hmv] at hc_lt
      rcases h1 with ⟨k, hk, hev⟩; rw [hsz_eq _ hc_lt] at hk; rw [hmv]
      exact ⟨k, hk, by rw [← hlit_eq _ hc_lt k hk]; exact hev⟩
    obtain ⟨k, hk, hev⟩ := hent β hβ'
    exact ⟨k, hk, by rw [hmv_b, hmv, hge5 _ (k_rge 5 8 rfl)]; simpa only [hmv] using hev⟩

private theorem dk6_ready_of_ticks {scr0 scra : List (BitVec 32)}
    {mv uip jlvl nkl nres tk' : BitVec 32} (hmv : scra[fkhMaxV]?.getD 0#32 = mv)
    (hmv_lo : 256 ≤ mv.toNat) (hready : AnaReadySem scr0 scra uip jlvl nkl nres) :
    AnaReadySem scr0 (scra.set fkhTicks tk') uip jlvl nkl nres := by
  rcases hready with ⟨hinva, horiga, huip_lt, hjlvl_lt, huip_lvl, hjlvl_ex, hkl0, hkl_lt,
    hkl_bt, hres_lt, hent⟩
  have ⟨hinv', horig'⟩ := dk6_inv_of_set_ticks (tk := tk') hinva.1 hinva
  have hne : ∀ j, j ≠ fkhTicks → (scra.set fkhTicks tk')[j]? = scra[j]? :=
    fun _ h => List.getElem?_set_ne h.symm
  have hge_ne : ∀ a, 4224 + a ≠ fkhTicks := fun _ => (k_hdr_ne0 (i := fkhTicks) rfl).symm
  have hreg_ne : ∀ a b, 4224 + a + b ≠ fkhTicks := fun _ _ => (k_hdr_ne (i := fkhTicks) rfl).symm
  have hmv_t := hne fkhMaxV (d_true rfl)
  refine ⟨hinv', dk6_origPres_trans horiga horig',
    by rw [hne fkhNv (d_true rfl)]; exact huip_lt, by rw [hne fkhLvl (d_true rfl)]; exact hjlvl_lt,
    by rw [hne fkhLvl (d_true rfl), hne _ (hge_ne _)]; exact huip_lvl, ?_,
    by rw [hmv_t, hne _ (hge_ne _)]; exact hkl0,
    fun k hk => by rw [hmv_t, hne fkhNv (d_true rfl), hne _ (hreg_ne _ _)]; exact hkl_lt k hk,
    fun k hk1 hk2 => by
      dsimp only; rw [hmv_t, hne _ (hreg_ne _ _), hne _ (hge_ne _), hne fkhTrlEnd (d_true rfl)]
      have ⟨h1, j, hj, h2⟩ := hkl_bt k hk1 hk2
      exact ⟨h1, j, hj, by rw [hne _ (hreg_ne _ _)]; exact h2⟩,
    fun r hr => by rw [hmv_t, hne fkhNc (d_true rfl), hne _ (hreg_ne _ _)]; exact hres_lt r hr,
    fun β hβ => ?_⟩
  · rcases hjlvl_ex with rfl | ⟨ti, hti, htl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨ti, by rw [hne fkhTrlEnd (d_true rfl)]; exact hti, ?_⟩
      rw [hmv_t, hne _ (hreg_ne _ _), hne _ (hge_ne _)]; exact htl
  · have hβ' : ∀ r < nres.toNat,
        dk6Sat β scra
          (scra[4224 + 43 * (scra[fkhMaxV]?.getD 0#32).toNat + r]?.getD 0#32).toNat := by
      intro r hr; have h1 := hβ r hr; rw [hmv_t, hne _ (hreg_ne _ _)] at h1
      exact (dk6_sat_of_set_aux (mv := mv.toNat) (by rw [hmv]) hmv_lo (Or.inl rfl)).mp h1
    obtain ⟨k, hk, hev⟩ := hent β hβ'
    exact ⟨k, hk, by rw [hmv_t, hne _ (hreg_ne _ _)]; exact hev⟩

/-! ## 2. Compiled Post-Resolution AST (`fidAnaPostResExpr`) -/

@[expose] public noncomputable def fidAnaJlvlMtfExpr (pScr cHdr : BitVec 64)
    (mv nv nana nres nkl uip : BitVec 32) : Expr Val Cont [Ty.bool] :=
  let o_mv4 : BitVec 32 := mv <<< 2
  let o_bump : BitVec 32 := 4224 + 7 * mv
  let o_kl : BitVec 32 := 4224 + 8 * mv
  Expr.group (sig := [[i32, i32]]) (fun Js => Blocks.cons (fun p_74 =>
    Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                args := (Arg.var p_74.snd.fst, Arg.var nkl, ()) } fun p_75 =>
    Expr.jnz (Arg.var p_75.fst)
      (scrOffPtr pScr (Arg.var o_kl) (Arg.var p_74.snd.fst) fun p =>
       Expr.load i32 (Arg.var p.fst) fun ld_8 =>
       Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                   args := (Arg.var ld_8, Arg.imm 1, ()) } fun p =>
       Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p =>
         Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                     args := (Arg.var p_74.snd.fst, Arg.imm 1, ()) } fun p_76 =>
         Expr.jump Js.fst (Arg.var p.fst, Arg.var p_76.fst, ())) Blocks.nil) fun Js =>
       Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                   args := (Arg.var p.fst, Arg.var nv, ()) } fun p_76 =>
       Expr.jnz (Arg.var p_76.fst)
         (scrOffPtr pScr (Arg.imm 4224) (Arg.var p.fst) fun p =>
          Expr.load i32 (Arg.var p.fst) fun ld_9 =>
          Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p =>
            Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
          Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
                      args := (Arg.var ld_9, Arg.var p_74.fst, ()) } fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
               Expr.jump Js.fst (Arg.var ld_9, ())) Blocks.nil) fun Js =>
             Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
                         args := (Arg.var p_74.snd.fst, Arg.imm 1, ()) } fun p =>
             Expr.jnz (Arg.var p.fst)
               (scrOffPtr pScr (Arg.var o_kl) (Arg.var p_74.snd.fst) fun p =>
                scrOffPtr pScr (Arg.var o_kl) (Arg.imm 1) fun p_80 =>
                Expr.load i32 (Arg.var p_80.fst) fun ld_10 =>
                Expr.store (Arg.var ld_10) (Arg.var p.fst)
                  (scrOffPtr pScr (Arg.var o_kl) (Arg.imm 1) fun p =>
                   Expr.store (Arg.var ld_8) (Arg.var p.fst) (Expr.jump Js.fst ())))
               (Expr.jump Js.fst ()))
            (Expr.jump Js.fst (Arg.var p_74.fst, ())))
         (Expr.jump Js.fst (Arg.var p_74.fst, ())))
      (Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p_76 =>
        Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                    args := (Arg.var p_76.fst, Arg.var nana, ()) } fun p_77 =>
        Expr.jnz (Arg.var p_77.fst)
          (scrOffPtr pScr (Arg.var o_bump) (Arg.var p_76.fst) fun p_81 =>
           Expr.load i32 (Arg.var p_81.fst) fun ld =>
           Expr.call (as := [i64, i32]) (bs := []) "kissat_def_kitten_mtf"
             (Arg.var cHdr, Arg.var ld, PUnit.unit) fun _ =>
           Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                       args := (Arg.var p_76.fst, Arg.imm 1, ()) } fun p =>
           Expr.jump Js.fst (Arg.var p.fst, ()))
          (scrIdxPtr pScr (Arg.imm 4193) fun p_80 =>
           Expr.load i32 (Arg.var p_80.fst) fun ld_8 =>
           scrIdxPtr pScr (Arg.imm 4206) fun p_83 =>
           Expr.load i32 (Arg.var p_83.fst) fun ld_9 =>
           Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool (by decide),
                       args := (Arg.var ld_8, Arg.var o_mv4, ()) } fun p_84 =>
           Expr.jnz (Arg.var p_84.fst) (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ()))
             (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var ld_9, Arg.var nkl, ()) } fun p_85 =>
              Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var p_85.fst, Arg.var nres, ()) } fun p_86 =>
              scrIdxPtr pScr (Arg.imm 4207) fun p_89 =>
              Expr.load i32 (Arg.var p_89.fst) fun ld_10 =>
              Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
                          args := (Arg.var p_86.fst, Arg.var ld_10, ()) } fun p_90 =>
              Expr.jnz (Arg.var p_90.fst) (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ()))
                (Expr.call (as := [i64, i64]) (bs := []) "kissat_def_kitten_add_ticks"
                   (Arg.var cHdr, Arg.imm 1, PUnit.unit) fun _ =>
                 fidAnaCommitExpr pScr cHdr mv nres nkl ld_8 ld_9 uip p_74.fst))))
        Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) Blocks.nil)
  fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 1, ())

@[expose] public noncomputable def fidAnaPostResExpr (pScr cHdr : BitVec 64)
    (mv nv uip : BitVec 32) : Expr Val Cont [Ty.bool] :=
  let o_mv2 : BitVec 32 := mv <<< 1
  let o_seen : BitVec 32 := 4224 + 6 * mv
  let o_bump : BitVec 32 := 4224 + 7 * mv
  let o_kl : BitVec 32 := 4224 + 8 * mv
  scrIdxPtr pScr (Arg.imm 4208) fun p_55 => Expr.load i32 (Arg.var p_55.fst) fun ld_5 =>
  Expr.group (sig := [[i32]]) (fun _ => Blocks.cons (fun p_56 =>
    Expr.group (sig := [[i32]]) (fun Js => Blocks.cons (fun p_57 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                  args := (Arg.var p_57.fst, Arg.var p_56.fst, ()) } fun p_58 =>
      Expr.jnz (Arg.var p_58.fst)
        (scrOffPtr pScr (Arg.var o_bump) (Arg.var p_57.fst) fun p =>
         Expr.load i32 (Arg.var p.fst) fun ld_6 =>
         Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
           Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                       args := (Arg.var p_57.fst, Arg.imm 1, ()) } fun p =>
           Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                     args := (Arg.var ld_6, Arg.var nv, ()) } fun p =>
         Expr.jnz (Arg.var p.fst)
           (scrOffPtr pScr (Arg.var o_seen) (Arg.var ld_6) fun p =>
            scrOffPtr pScr (Arg.var o_seen) (Arg.var ld_6) fun p_62 =>
            Expr.load i32 (Arg.var p_62.fst) fun ld =>
            Expr.let_ { sig := [i32], code := OpCode.not i32, args := (Arg.imm 2, ()) } fun p_63 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                        args := (Arg.var ld, Arg.var p_63.fst, ()) } fun p_64 =>
            Expr.store (Arg.var p_64.fst) (Arg.var p.fst) (Expr.jump Js.fst ()))
           (Expr.jump Js.fst ()))
        (scrIdxPtr pScr (Arg.imm 4210) fun p_61 => Expr.load i32 (Arg.var p_61.fst) fun ld_6 =>
         scrIdxPtr pScr (Arg.imm 4209) fun p_64 => Expr.load i32 (Arg.var p_64.fst) fun ld_7 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                     args := (Arg.var uip, Arg.imm 4294967295, ()) } fun p_65 =>
         Expr.jnz (Arg.var p_65.fst) (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ()))
           (Expr.let_ { sig := [i32, i32], code := OpCode.shl i32,
                        args := (Arg.var nv, Arg.imm 1, ()) } fun p_66 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool (by decide),
                        args := (Arg.var uip, Arg.var p_66.fst, ()) } fun p_67 =>
            Expr.jnz (Arg.var p_67.fst) (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ()))
              (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
                           args := (Arg.var ld_6, Arg.var o_mv2, ()) } fun p_68 =>
               Expr.jnz (Arg.var p_68.fst) (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ()))
                 (Expr.let_ { sig := [i32, i32],
                              code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                              args := (Arg.var ld_7, Arg.imm 0, ()) } fun p_69 =>
                  Expr.jnz (Arg.var p_69.fst) (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ()))
                    (Expr.let_ { sig := [i32, i32],
                                 code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
                                 args := (Arg.var ld_7, Arg.var mv, ()) } fun p_70 =>
                     Expr.jnz (Arg.var p_70.fst) (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ()))
                       (scrIdxPtr pScr (Arg.var o_kl) fun p_73 =>
                        Expr.store (t := i32) (Arg.var uip) (Arg.var p_73.fst)
                          (fidAnaJlvlMtfExpr pScr cHdr mv nv p_56.fst ld_6 ld_7 uip))))))))
      Blocks.nil) fun Js => Expr.jump Js.fst (Arg.imm 0, ())) Blocks.nil) fun Js =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
              args := (Arg.var ld_5, Arg.var mv, ()) } fun p =>
  Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.var mv, ()))
    (Expr.jump Js.fst (Arg.var ld_5, ()))

/-! ## 3. WP Proofs (`fidAna_jlvl_mtf_wp` & `fidAna_post_res_wp`) -/

private theorem fidAna_jlvl_mtf_wp (Γ : Env) (Fr : Fa1Frame) (h : FullHdr) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [Ty.bool]) (X : XPost) (scr0 scrb0 : List (BitVec 32))
    (confl_cid nv nana nres nkl uip : BitVec 32) (mb0 : Mem 64)
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" (defKittenAddTicksSpecWith Fr))
    (hBt : Γ.Has "kissat_def_kitten_backtrack" (fa1KittenBacktrackSpecWith Fr))
    (hMtf : Γ.Has "kissat_def_kitten_mtf" (defKittenMtfSpecWith Fr))
    (hWatch : Γ.Has "kissat_def_kitten_watch" (defKittenWatchSpecWith Fr))
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scr0) (h4214 : 4214 < scr0.length) :
    let mv := scr0[4214]'h4214
    256 ≤ mv.toNat → mv.toNat ≤ 8192 → nv.toNat ≤ mv.toNat →
    scr0[fkhNv]?.getD 0#32 = nv →
    nana.toNat ≤ mv.toNat → nres.toNat ≤ 2 * mv.toNat →
    1 ≤ nkl.toNat → nkl.toNat ≤ mv.toNat →
    FidAnaInv scr0 mv.toNat scrb0 →
    (AnaPre scr0 confl_cid →
      DefK6Inv scrb0 ∧ DefK6OrigPres scr0 scrb0 ∧
      uip.toNat < 2 * nv.toNat ∧
      (scrb0[4224 + uip.toNat / 2]?.getD 0#32).toNat = (scrb0[fkhLvl]?.getD 0#32).toNat ∧
      0 < (scrb0[fkhLvl]?.getD 0#32).toNat ∧
      scrb0[4224 + 8 * mv.toNat]?.getD 0#32 = uip ∧
      (∀ k, 1 ≤ k → k < nkl.toNat →
        let l := (scrb0[4224 + 8 * mv.toNat + k]?.getD 0#32).toNat
        l < 2 * nv.toNat ∧
        (scrb0[4224 + l / 2]?.getD 0#32).toNat < (scrb0[fkhLvl]?.getD 0#32).toNat ∧
        ∃ j < (scrb0[fkhTrlEnd]?.getD 0#32).toNat,
          (scrb0[4224 + 5 * mv.toNat + j]?.getD 0#32).toNat = l ^^^ 1) ∧
      (∀ r < nres.toNat, (scrb0[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat <
        (scrb0[fkhNc]?.getD 0#32).toNat) ∧
      (∀ β : Nat → Bool,
        (∀ r < nres.toNat, dk6Sat β scrb0 (scrb0[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat) →
        ∃ k < nkl.toNat, evalLitVal β (scrb0[4224 + 8 * mv.toNat + k]?.getD 0#32).toNat = true)) →
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb0 ⋆ R) mb0 →
    (∀ (ok : Bool) (scrb : List (BitVec 32)) (mb : Mem 64),
      FidK6BufOk scrb → FidAnaPost scr0 mv.toNat scrb → DefK6AnaPost scr0 confl_cid scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → Q (ok, ()) mb) →
    wp Γ Q X (fidAnaJlvlMtfExpr h.scratch_buf hp mv nv nana nres nkl uip) mb0 := by
  intro mv hmv_lo hmv_hi hnv_le hnv_eq hnana_le hnres_hi hnkl_lo hnkl_hi hkb0 hsemb0 hmb0 hQret
  have hmv_eq : scr0[4214]?.getD 0#32 = mv := (scr_getElem_getD h4214).symm
  have hmin := fidK6BufOk_min_len hok; have hcap_lt := fidK6BufOk_len_lt hok
  have hfit_0 := fidK6BufOk_fit hok; unfold fkhMaxV at hfit_0; rw [hmv_eq] at hfit_0
  have hbge : 4224 + 47 * mv.toNat ≤ scr0.length := Nat.le_trans (Nat.le_add_right _ _) hfit_0
  have h1_mv : 1 < mv.toNat := Nat.lt_of_lt_of_le (d_true rfl) hmv_lo
  let jlvlSem (scrb : List (BitVec 32)) (jlvl i : BitVec 32) : Prop :=
    AnaPre scr0 confl_cid →
      DefK6Inv scrb ∧ DefK6OrigPres scr0 scrb ∧
      uip.toNat < 2 * nv.toNat ∧ jlvl.toNat < (scrb[fkhLvl]?.getD 0#32).toNat ∧
      (scrb[4224 + uip.toNat / 2]?.getD 0#32).toNat = (scrb[fkhLvl]?.getD 0#32).toNat ∧
      (jlvl = 0#32 ∨ ∃ t < (scrb[fkhTrlEnd]?.getD 0#32).toNat,
        scrb[4224 + (scrb[4224 + 5 * mv.toNat + t]?.getD 0#32).toNat / 2]?.getD 0#32 = jlvl) ∧
      scrb[4224 + 8 * mv.toNat]?.getD 0#32 = uip ∧
      (∀ k, 1 ≤ k → k < nkl.toNat →
        let l := (scrb[4224 + 8 * mv.toNat + k]?.getD 0#32).toNat
        l < 2 * nv.toNat ∧ (scrb[4224 + l / 2]?.getD 0#32).toNat < (scrb[fkhLvl]?.getD 0#32).toNat ∧
        ∃ j < (scrb[fkhTrlEnd]?.getD 0#32).toNat,
          (scrb[4224 + 5 * mv.toNat + j]?.getD 0#32).toNat = l ^^^ 1) ∧
      (∀ k, 1 ≤ k → k < i.toNat →
        (scrb[4224 + (scrb[4224 + 8 * mv.toNat + k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
          jlvl.toNat) ∧
      (∀ r < nres.toNat, (scrb[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat <
        (scrb[fkhNc]?.getD 0#32).toNat) ∧
      (∀ β : Nat → Bool,
        (∀ r < nres.toNat, dk6Sat β scrb (scrb[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat) →
        ∃ k < nkl.toNat, evalLitVal β (scrb[4224 + 8 * mv.toNat + k]?.getD 0#32).toNat = true)
  dsimp only [fidAnaJlvlMtfExpr]
  refine wp_loop_group (ts := [i32, i32])
    (fun rem st mb => ∃ scrb : List (BitVec 32), FidAnaInv scr0 mv.toNat scrb ∧
      jlvlSem scrb st.1 st.2.1 ∧ 1 ≤ st.2.1.toNat ∧ st.2.1.toNat ≤ nkl.toNat ∧
      rem = nkl.toNat - st.2.1.toNat ∧ (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb)
    ?_ (fun L2 hL2 => head_wp_jump rfl rfl (hL2 (nkl.toNat - 1) (0#32, 1#32, ()) mb0
      ⟨scrb0, hkb0, fun hpre => by
        obtain ⟨hi0, ho0, hu0, hul0, hl0, hk0, hkr, hr0, he0⟩ := hsemb0 hpre
        exact ⟨hi0, ho0, hu0, hl0, hul0, Or.inl rfl, hk0, hkr,
          fun _ h1 h2 => absurd h2 (Nat.not_lt_of_ge h1), hr0, he0⟩,
        d_true rfl, hnkl_lo, rfl, hmb0⟩))
  rintro L2 rem2 ⟨jlvl, i, ⟨⟩⟩ mb hL2 ⟨scrb, hkb, hsemb, hi_lo, hi_le, hrem2, hmb⟩; subst hrem2
  have hlb := hkb.1
  have hmv_b : scrb[fkhMaxV]?.getD 0#32 = mv := by
    unfold fkhMaxV; rw [hkb.2.2.2.2.2.1 4214 (d_true rfl) (d_true rfl), hmv_eq]
  have hnv_b : scrb[fkhNv]?.getD 0#32 = nv := by
    unfold fkhNv; rw [hkb.2.1 4192 (d_true rfl)]; exact hnv_eq
  refine scr_jnz_ult (fun hi_lt => ?_) (fun hi_ge => ?_)
  · change i.toNat < nkl.toNat at hi_lt; have hi_mv := Nat.lt_of_lt_of_le hi_lt hnkl_hi
    have hi1 := scr_bv32_add1 (n_succ_u32 hi_mv hmv_hi)
    have hi_len : 4224 + 8 * mv.toNat + i.toNat < scrb.length := hlb.symm ▸ k_rlen 8 hi_mv hbge rfl
    refine scr_off_load_wp (n := 4224 + 8 * mv.toNat + i.toNat) (k_roff 8 hi_mv hmv_hi rfl rfl)
      hi_len hmb <| head_wp_lshr rfl rfl ?_
    let kl_l := scrb[4224 + 8 * mv.toNat + i.toNat]'hi_len
    let invI : BitVec 32 × List (BitVec 32) → Mem 64 → Prop := fun st mc =>
      FidAnaInv scr0 mv.toNat st.2 ∧ jlvlSem st.2 st.1 (i + 1#32) ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2 ⋆ R) mc
    refine wp_join_state (ts := [i32]) (fun st : BitVec 32 × List (BitVec 32) => (st.1, ()))
      invI (fun _ st mc hst => head_wp_add rfl rfl <| head_wp_jump rfl rfl
        (hL2 (nkl.toNat - (i + 1#32).toNat) (st.1, i + 1#32, ()) mc
          (hi1 ▸ Nat.sub_lt_sub_left hi_lt (Nat.lt_succ_self _)) ⟨st.2, hst.1, hst.2.1,
            hi1 ▸ Nat.le_trans hi_lo (Nat.le_succ _), hi1 ▸ Nat.succ_le_of_lt hi_lt, rfl, hst.2.2⟩))
      (fun J3 hJ3 => ?_)
    have hkl_gd : scrb[4224 + 8 * mv.toNat + i.toNat]?.getD 0#32 = kl_l :=
      (scr_getElem_getD hi_len).symm
    refine scr_jnz_ult (fun hkv_lt => ?_) (fun hkv_ge => ?_)
    · change (kl_l >>> (1 : Nat)).toNat < nv.toNat at hkv_lt; rw [scr_bv32_lshr1_nat] at hkv_lt
      have hkv_mv := Nat.lt_of_lt_of_le hkv_lt hnv_le
      have hlv_len : 4224 + kl_l.toNat / 2 < scrb.length :=
        hlb.symm ▸ Nat.lt_of_lt_of_le (k_r0 47 hkv_mv rfl) hbge
      refine scr_imm_off_load_wp (n := 4224 + kl_l.toNat / 2) (by
          change (4224#32 + (kl_l >>> (1 : Nat))).toNat = _
          rw [scr_off0_add (by
            rw [scr_bv32_lshr1_nat]
            exact Nat.lt_of_lt_of_le hkv_mv (Nat.le_trans hmv_hi (d_true rfl))),
            scr_bv32_lshr1_nat]) hlv_len hmb ?_
      let il := scrb[4224 + kl_l.toNat / 2]'hlv_len
      have hil_gd : scrb[4224 + kl_l.toNat / 2]?.getD 0#32 = il := (scr_getElem_getD hlv_len).symm
      refine wp_join_state (ts := [i32]) (fun st : BitVec 32 × List (BitVec 32) => (st.1, ()))
        invI (fun _ st mc hst => head_wp_jump rfl rfl (hJ3 st mc hst)) (fun J4 hJ4 => ?_)
      refine scr_jnz_ugt (fun hil_gt => ?_) (fun hil_le => ?_)
      · change jlvl.toNat < il.toNat at hil_gt
        refine wp_join0 (fun mc => ∃ scrc, invI (il, scrc) mc)
          (fun _ mc hsc => Exists.elim hsc fun scrc h => head_wp_jump rfl rfl (hJ4 (il, scrc) mc h))
          (fun J5 hJ5 => ?_)
        refine scr_jnz_ugt_imm (fun hi_gt1 => ?_) (fun hi_le1 => ?_)
        · change 1 < i.toNat at hi_gt1
          have h1_len : 4224 + 8 * mv.toNat + 1 < scrb.length := hlb.symm ▸ k_rlen 8 h1_mv hbge rfl
          have h1_off : (4224#32 + 8#32 * mv + 1#32).toNat = 4224 + 8 * mv.toNat + 1 :=
            k_roff 8 h1_mv hmv_hi rfl rfl
          refine head_wp_add rfl rfl <|
            scr_ptr_wp (n := 4224 + 8 * mv.toNat + i.toNat) (k_roff 8 hi_mv hmv_hi rfl rfl) <|
            head_wp_add rfl rfl <| scr_ptr_wp (n := 4224 + 8 * mv.toNat + 1) h1_off <|
            scr_load_at_wp (n := 4224 + 8 * mv.toNat + 1) h1_len hmb <|
            scr_store_at_wp (n := 4224 + 8 * mv.toNat + i.toNat) hi_len hmb fun m1 hm1 =>
            head_wp_add rfl rfl <| scr_ptr_wp (n := 4224 + 8 * mv.toNat + 1) h1_off <|
            scr_store_at_wp (n := 4224 + 8 * mv.toNat + 1) (scr_len_set_lt h1_len) hm1
              fun m2 hm2 => head_wp_jump rfl rfl (hJ5 m2 ?_)
          let l1 := scrb[4224 + 8 * mv.toNat + 1]'h1_len
          let scrc1 := scrb.set (4224 + 8 * mv.toNat + i.toNat) l1
          let scrc := scrc1.set (4224 + 8 * mv.toNat + 1) kl_l
          have hi_in89 := k_in_r 8 hi_mv; have h1_in89 := k_in_r 8 h1_mv
          have hkc1 : FidAnaInv scr0 mv.toNat scrc1 := fidAnaInv_eq_set rfl
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨k_rge 6 8 rfl, hi_in89.2⟩)))) hkb
          have hkc : FidAnaInv scr0 mv.toNat scrc := fidAnaInv_eq_set rfl
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨k_rge 6 8 rfl, h1_in89.2⟩)))) hkc1
          refine ⟨scrc, hkc, fun hpre => ?_, hm2⟩
          obtain ⟨hinvb, horigb, hu_lt, _, hu_lv, _, hk0, hkr, hk_le, hr_lt, hent⟩ := hsemb hpre
          have hinv1 := dk6_inv_of_set_kl (mv := mv.toNat) (by rw [hmv_b]) hmv_lo hi_in89
            (fidAnaInv_bufOk hok h4214 hmv_eq hmv_hi hkc1) hinvb horigb
          have hmv_c1 : (scrc1[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
            dsimp only [scrc1]; rw [List.getElem?_set_ne (k_hdr_ne rfl).symm, hmv_b]
          have hinv2 := dk6_inv_of_set_kl (mv := mv.toNat) hmv_c1 hmv_lo h1_in89
            (fidAnaInv_bufOk hok h4214 hmv_eq hmv_hi hkc) hinv1.1 hinv1.2
          have hne_c : ∀ idx, idx ≠ 4224 + 8 * mv.toNat + 1 → idx ≠ 4224 + 8 * mv.toNat + i.toNat →
              scrc[idx]? = scrb[idx]? := fun idx h1 h2 => by
            dsimp only [scrc, scrc1]
            rw [List.getElem?_set_ne h1.symm, List.getElem?_set_ne h2.symm]
          have hget_1 : scrc[4224 + 8 * mv.toNat + 1]?.getD 0#32 = kl_l := by
            dsimp only [scrc, scrc1]
            rw [List.getElem?_set_self (scr_len_set_lt h1_len), Option.getD_some]
          have hget_i : scrc[4224 + 8 * mv.toNat + i.toNat]?.getD 0#32 = l1 := by
            dsimp only [scrc, scrc1]
            rw [List.getElem?_set_ne (k_same_ne (Nat.ne_of_lt hi_gt1)),
              List.getElem?_set_self hi_len, Option.getD_some]
          have hl1_gd : scrb[4224 + 8 * mv.toNat + 1]?.getD 0#32 = l1 :=
            (scr_getElem_getD h1_len).symm
          have hki := hkr i.toNat hi_lo hi_lt; dsimp only at hki; rw [hkl_gd, hil_gd] at hki
          have hlv_eq : ∀ v < mv.toNat, scrc[4224 + v]? = scrb[4224 + v]? := fun v hv =>
            hne_c _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_r0 8 hv rfl) (Nat.le_add_right _ _)))
              (Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_r0 8 hv rfl) (Nat.le_add_right _ _)))
          have htrl_eq :
              ∀ t < mv.toNat, scrc[4224 + 5 * mv.toNat + t]? = scrb[4224 + 5 * mv.toNat + t]? :=
            fun _ ht => hne_c _ (k_rne 5 8 ht rfl) (k_rne 5 8 ht rfl)
          have hlvl_c := hne_c fkhLvl (k_hdr_ne rfl) (k_hdr_ne rfl)
          have hte_c := hne_c fkhTrlEnd (k_hdr_ne rfl) (k_hdr_ne rfl)
          have hte_le := Nat.le_trans (hnv_b ▸ hinvb.2.2.2.2.1.1) hnv_le
          have h1_nkl := Nat.lt_trans hi_gt1 hi_lt
          have hres_eq : ∀ r, scrc[4224 + 43 * mv.toNat + r]? = scrb[4224 + 43 * mv.toNat + r]? :=
            fun _ => hne_c _ (k_rne 8 43 h1_mv rfl).symm (k_rne 8 43 hi_mv rfl).symm
          dsimp only
          refine ⟨hinv2.1, hinv2.2, hu_lt, by rw [hlvl_c]; exact hki.2.1,
            by rw [hlvl_c, hlv_eq _ (Nat.lt_of_lt_of_le (n_div2_lt hu_lt) hnv_le)]; exact hu_lv, ?_,
            by rw [hne_c (4224 + 8 * mv.toNat) (Nat.ne_of_lt (Nat.lt_add_of_pos_right (d_true rfl)))
                (Nat.ne_of_lt (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (d_true rfl) hi_lo)))]
               exact hk0,
            fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_,
            fun r hr => by
              rw [hne_c fkhNc (k_hdr_ne rfl) (k_hdr_ne rfl), hres_eq]; exact hr_lt r hr,
            fun β hβ => ?_⟩
          · obtain ⟨j, hj, htj⟩ := hki.2.2
            exact Or.inr ⟨j, by rw [hte_c]; exact hj, by
              rw [htrl_eq j (Nat.lt_of_lt_of_le hj hte_le), htj, fa1_nat_xor1_div2,
                hlv_eq _ hkv_mv]; exact hil_gd⟩
          · have htr_lift : ∀ {l : Nat},
                (∃ j < (scrb[fkhTrlEnd]?.getD 0#32).toNat,
                  (scrb[4224 + 5 * mv.toNat + j]?.getD 0#32).toNat = l) →
                ∃ j < (scrb[fkhTrlEnd]?.getD 0#32).toNat,
                  (scrc[4224 + 5 * mv.toNat + j]?.getD 0#32).toNat = l := fun h =>
              Exists.elim h fun j hj => ⟨j, hj.1, by
                rw [htrl_eq j (Nat.lt_of_lt_of_le hj.1 hte_le)]; exact hj.2⟩
            by_cases hk_1 : k = 1
            · subst hk_1; rw [hget_1, hlvl_c, hte_c, hlv_eq _ hkv_mv, hil_gd]
              exact ⟨hki.1, hki.2.1, htr_lift hki.2.2⟩
            · by_cases hk_i : k = i.toNat
              · subst hk_i; rw [hget_i, hlvl_c, hte_c]
                have h1 := hkr 1 (Nat.le_refl _) h1_nkl; dsimp only at h1; rw [hl1_gd] at h1
                rw [hlv_eq _ (Nat.lt_of_lt_of_le (n_div2_lt h1.1) hnv_le)]
                exact ⟨h1.1, h1.2.1, htr_lift h1.2.2⟩
              · rw [hne_c _ (k_same_ne hk_1) (k_same_ne hk_i), hlvl_c, hte_c]
                have hk0' := hkr k hk1 hk2; dsimp only at hk0'
                rw [hlv_eq _ (Nat.lt_of_lt_of_le (n_div2_lt hk0'.1) hnv_le)]
                exact ⟨hk0'.1, hk0'.2.1, htr_lift hk0'.2.2⟩
          · rw [hi1] at hk2
            by_cases hk_1 : k = 1
            · subst hk_1; rw [hget_1, hlv_eq _ hkv_mv, hil_gd]; exact Nat.le_refl _
            · by_cases hk_i : k = i.toNat
              · subst hk_i; rw [hget_i]
                have h1 := hkr 1 (Nat.le_refl _) h1_nkl; dsimp only at h1; rw [hl1_gd] at h1
                rw [hlv_eq _ (Nat.lt_of_lt_of_le (n_div2_lt h1.1) hnv_le)]
                have hle1 := hk_le 1 (Nat.le_refl _) hi_gt1; rw [hl1_gd] at hle1
                exact Nat.le_of_lt (Nat.lt_of_le_of_lt hle1 hil_gt)
              · rw [hne_c _ (k_same_ne hk_1) (k_same_ne hk_i)]
                have hlt_i := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk2) hk_i
                have hk0' := hkr k hk1 (Nat.lt_trans hlt_i hi_lt); dsimp only at hk0'
                rw [hlv_eq _ (Nat.lt_of_lt_of_le (n_div2_lt hk0'.1) hnv_le)]
                exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hk_le k hk1 hlt_i) hil_gt)
          · have hβ' : ∀ r < nres.toNat,
                dk6Sat β scrb (scrb[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat := fun r hr => by
              have h1 := hβ r hr; rw [hres_eq] at h1
              have h2 := (dk6_sat_of_set_aux (mv := mv.toNat) (idx := 4224 + 8 * mv.toNat + 1)
                hmv_c1 hmv_lo (Or.inr (Or.inr h1_in89))).mp h1
              exact (dk6_sat_of_set_aux (mv := mv.toNat) (idx := 4224 + 8 * mv.toNat + i.toNat)
                (by rw [hmv_b]) hmv_lo (Or.inr (Or.inr hi_in89))).mp h2
            obtain ⟨k, hk, hev⟩ := hent β hβ'
            by_cases hk_1 : k = 1
            · subst hk_1; exact ⟨i.toNat, hi_lt, by rw [hget_i, ← hl1_gd]; exact hev⟩
            · by_cases hk_i : k = i.toNat
              · subst hk_i; exact ⟨1, h1_nkl, by rw [hget_1, ← hkl_gd]; exact hev⟩
              · exact ⟨k, hk, by rw [hne_c _ (k_same_ne hk_1) (k_same_ne hk_i)]; exact hev⟩
        · change i.toNat ≤ 1 at hi_le1
          have hi_eq1 : i.toNat = 1 := Nat.le_antisymm hi_le1 hi_lo
          refine head_wp_jump rfl rfl (hJ5 mb ⟨scrb, hkb, fun hpre => ?_, hmb⟩)
          obtain ⟨hinvb, horigb, hu_lt, _, hu_lv, _, hk0, hkr, _, hr_lt, hent⟩ := hsemb hpre
          have hki := hkr i.toNat hi_lo hi_lt; dsimp only at hki; rw [hkl_gd, hil_gd] at hki
          refine ⟨hinvb, horigb, hu_lt, hki.2.1, hu_lv, ?_, hk0, hkr,
            fun k hk1 hk2 => ?_, hr_lt, hent⟩
          · obtain ⟨j, hj, htj⟩ := hki.2.2
            exact Or.inr ⟨j, hj, by rw [htj, fa1_nat_xor1_div2]; exact hil_gd⟩
          · rw [hi1] at hk2; have hk_eq := Nat.le_antisymm (Nat.le_of_lt_succ hk2) (hi_eq1 ▸ hk1)
            subst hk_eq; rw [hkl_gd, hil_gd]; exact Nat.le_refl _
      · change il.toNat ≤ jlvl.toNat at hil_le
        refine head_wp_jump rfl rfl (hJ4 (jlvl, scrb) mb ⟨hkb, fun hpre => ?_, hmb⟩)
        obtain ⟨hinvb, horigb, hu_lt, hjl_lt, hu_lv, hjl_ex, hk0, hkr, hk_le, hr_lt, hent⟩ :=
          hsemb hpre
        refine ⟨hinvb, horigb, hu_lt, hjl_lt, hu_lv, hjl_ex, hk0, hkr, fun k hk1 hk2 => ?_,
          hr_lt, hent⟩
        rw [hi1] at hk2
        by_cases hki : k < i.toNat
        · exact hk_le k hk1 hki
        · rw [Nat.le_antisymm (Nat.le_of_lt_succ hk2) (Nat.le_of_not_lt hki), hkl_gd, hil_gd]
          exact hil_le
    · change nv.toNat ≤ (kl_l >>> (1 : Nat)).toNat at hkv_ge; rw [scr_bv32_lshr1_nat] at hkv_ge
      refine head_wp_jump rfl rfl (hJ3 (jlvl, scrb) mb ⟨hkb, fun hpre => ?_, hmb⟩)
      have hki := (hsemb hpre).2.2.2.2.2.2.2.1 i.toNat hi_lo hi_lt; rw [hkl_gd] at hki
      exact absurd (n_div2_lt hki.1) (Nat.not_lt_of_ge hkv_ge)
  · change nkl.toNat ≤ i.toNat at hi_ge; have hi_eq := Nat.le_antisymm hi_le hi_ge
    have hready_b : AnaPre scr0 confl_cid → AnaReadySem scr0 scrb uip jlvl nkl nres := by
      intro hpre
      obtain ⟨hinvb, horigb, hu_lt, hjl_lt, hu_lv, hjl_ex, hk0, hkr, hk_le, hr_lt, hent⟩ :=
        hsemb hpre
      refine ⟨hinvb, horigb, by rw [hnv_b]; exact hu_lt, hjl_lt, hu_lv,
        by simpa only [hmv_b] using hjl_ex, by simpa only [hmv_b] using hk0, fun k hk => ?_,
        fun k hk1 hk2 => by rw [hmv_b]; exact ⟨hk_le k hk1 (hi_eq.symm ▸ hk2), (hkr k hk1 hk2).2.2⟩,
        fun r hr => by simpa only [hmv_b] using hr_lt r hr,
        fun β hβ => by simpa only [hmv_b] using hent β (by simpa only [hmv_b] using hβ)⟩
      rw [hmv_b, hnv_b]
      by_cases hk0' : k = 0
      · subst hk0'; rw [Nat.add_zero, hk0]; exact hu_lt
      · exact (hkr k (Nat.pos_of_ne_zero hk0') hk).1
    refine wp_loop_group (ts := [i32])
      (fun rem st me => ∃ scre : List (BitVec 32), FidAnaInv scr0 mv.toNat scre ∧
        (AnaPre scr0 confl_cid → AnaReadySem scr0 scre uip jlvl nkl nres) ∧
        st.1.toNat ≤ nana.toNat ∧ rem = nana.toNat - st.1.toNat ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scre ⋆ R) me)
      ?_ (fun L3 hL3 => head_wp_jump rfl rfl (hL3 nana.toNat (0#32, ()) mb
        ⟨scrb, hkb, hready_b, Nat.zero_le _, rfl, hmb⟩))
    rintro L3 rem3 ⟨ai, ⟨⟩⟩ me hL3 ⟨scre, hke, hseme, hai_le, hrem3, hme⟩; subst hrem3
    have hle := hke.1
    have hmv_e : scre[fkhMaxV]?.getD 0#32 = mv := by
      unfold fkhMaxV; rw [hke.2.2.2.2.2.1 4214 (d_true rfl) (d_true rfl), hmv_eq]
    obtain ⟨hpost_e, hbuf_e⟩ := fidAnaInv_to_post_ok hok h4214 hmv_eq hmv_hi hke
    refine scr_jnz_ult (fun hai_lt => ?_) (fun hai_ge => ?_)
    · change ai.toNat < nana.toNat at hai_lt; have hai_mv := Nat.lt_of_lt_of_le hai_lt hnana_le
      have hai1 := scr_bv32_add1 (n_succ_u32 hai_mv hmv_hi)
      refine scr_off_load_wp (n := 4224 + 7 * mv.toNat + ai.toNat) (k_roff 7 hai_mv hmv_hi rfl rfl)
        (hle.symm ▸ k_rlen 7 hai_mv hbge rfl) hme <|
        fidAna_call_mtf hMtf hFr hok h4214 hmv_eq hmv_hi hme hke
          (fun scrf mf hkf hfr_m hmf => head_wp_add rfl rfl <| head_wp_jump rfl rfl
            (hL3 (nana.toNat - (ai + 1#32).toNat) (ai + 1#32, ()) mf
              (hai1 ▸ Nat.sub_lt_sub_left hai_lt (Nat.lt_succ_self _))
              ⟨scrf, hkf, fun hpre => dk6_ready_of_mtf (fidAnaInv_bufOk hok h4214 hmv_eq hmv_hi hkf)
                (hkf.1.trans hle.symm) hmv_e hmv_lo hfr_m (hseme hpre),
                hai1 ▸ Nat.succ_le_of_lt hai_lt, rfl, hmf⟩))
    · have h4193 : 4193 < scre.length := hle.symm ▸ k_hdr_lt hbge rfl
      have h4206 : 4206 < scre.length := hle.symm ▸ k_hdr_lt hbge rfl
      have h4207 : 4207 < scre.length := hle.symm ▸ k_hdr_lt hbge rfl
      have hret_f : wp Γ Q X (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ())) me :=
        head_wp_ret rfl (hQret false scre me hbuf_e hpost_e
          (fun h1 h2 h3 h4 => let hr := hseme ⟨h1, h2, h3, h4⟩; ⟨hr.1, hr.2.1⟩) hme)
      refine scr_imm_load_wp (n := 4193) rfl h4193 hme <|
        scr_imm_load_wp (n := 4206) rfl h4206 hme ?_
      let nc := scre[4193]'h4193; let alen := scre[4206]'h4206
      refine scr_jnz_uge (fun _ => hret_f) (fun hnc_lt => ?_)
      change nc.toNat < (mv <<< 2#32).toNat at hnc_lt
      rw [fa1_bv32_shl2 (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 hmv_hi) (d_true rfl))] at hnc_lt
      refine head_wp_add rfl rfl <| head_wp_add rfl rfl <|
        scr_imm_load_wp (n := 4207) rfl h4207 hme ?_
      let acap := scre[4207]'h4207
      refine scr_jnz_ugt (fun _ => hret_f) (fun halen_le => ?_)
      change ((alen + nkl) + nres).toNat ≤ acap.toNat at halen_le
      have hnc_eq : scr0[4193]? = some nc :=
        (hke.2.1 4193 (d_true rfl)).symm.trans (List.getElem?_eq_getElem h4193)
      have hal_eq : scr0[4206]? = some alen :=
        (hke.2.2.2.1 4206 (d_true rfl) (d_true rfl)).symm.trans (List.getElem?_eq_getElem h4206)
      have hac_eq : scr0[4207]? = some acap :=
        (hke.2.2.2.1 4207 (d_true rfl) (d_true rfl)).symm.trans (List.getElem?_eq_getElem h4207)
      have h4207_0 : 4207 < scr0.length := k_hdr_lt hbge rfl
      have hac_get : scr0[4207]'h4207_0 = acap :=
        Option.some.inj ((List.getElem?_eq_getElem h4207_0).symm.trans hac_eq)
      have hac_fit : 4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length := by
        unfold fkhAcap at hfit_0; rwa [hac_eq, Option.getD_some] at hfit_0
      have hal_lt : alen.toNat < 2 ^ 30 := by
        have ha := fidK6BufOk_alen_le hbuf_e; unfold fkhAlen fkhAcap at ha
        rw [← scr_getElem_getD h4206, ← scr_getElem_getD h4207] at ha
        exact Nat.lt_of_le_of_lt
          (Nat.le_trans ha (Nat.le_trans (Nat.le_add_left _ _) hac_fit)) hcap_lt
      have h1_u32 : alen.toNat + nkl.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le
        (Nat.add_lt_add_of_lt_of_le hal_lt (Nat.le_trans hnkl_hi hmv_hi)) (d_true rfl)
      rw [scr_bv32_add (by
        rw [scr_bv32_add h1_u32]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le
          (Nat.add_lt_add_of_lt_of_le hal_lt (Nat.le_trans hnkl_hi hmv_hi))
          (Nat.le_trans hnres_hi (Nat.mul_le_mul_left 2 hmv_hi))) (d_true rfl)),
        scr_bv32_add h1_u32] at halen_le
      refine fidAna_call_add_ticks hTicks hFr hmin hme hke (fun tk' mf hkf hmf => ?_)
      refine fidAna_commit_wp Γ Fr h hp R Q X scr0 (scre.set fkhTicks tk') confl_cid nres nkl nc
        alen uip jlvl mf hBt hWatch hAssign hFr hok h4214 hmv_lo hmv_hi
        (hac_get.symm ▸ hac_fit) hcap_lt hnc_eq hal_eq (List.getElem?_eq_getElem h4207_0)
        hnc_lt hnkl_lo hnkl_hi hnres_hi (hac_get.symm ▸ halen_le)
        hkf (fun hpre => dk6_ready_of_ticks hmv_e hmv_lo (hseme hpre)) hmf hQret

public theorem fidAna_post_res_wp (Γ : Env) (Fr : Fa1Frame) (h : FullHdr) (hp : BitVec 64)
    (R : Mem 64 → Prop) (Q : Post [Ty.bool]) (X : XPost) (scr0 scr_in : List (BitVec 32))
    (confl_cid nv uip : BitVec 32) (m_in : Mem 64)
    (hTicks : Γ.Has "kissat_def_kitten_add_ticks" (defKittenAddTicksSpecWith Fr))
    (hBt : Γ.Has "kissat_def_kitten_backtrack" (fa1KittenBacktrackSpecWith Fr))
    (hMtf : Γ.Has "kissat_def_kitten_mtf" (defKittenMtfSpecWith Fr))
    (hWatch : Γ.Has "kissat_def_kitten_watch" (defKittenWatchSpecWith Fr))
    (hAssign : Γ.Has "kissat_def_kitten_assign" (fa1KittenAssignSpecWith Fr))
    (hFr : Fr hp h scr0.length R) (hok : FidK6BufOk scr0) (h4214 : 4214 < scr0.length) :
    let mv := scr0[4214]'h4214
    nv.toNat ≤ mv.toNat → scr0[fkhNv]?.getD 0#32 = nv →
    FidAnaInv scr0 mv.toNat scr_in →
    (AnaPre scr0 confl_cid → AnaPostResSem scr0 scr_in uip) →
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr_in ⋆ R) m_in →
    (∀ (ok : Bool) (scrb : List (BitVec 32)) (mb : Mem 64),
      FidK6BufOk scrb → FidAnaPost scr0 mv.toNat scrb → DefK6AnaPost scr0 confl_cid scrb →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb → Q (ok, ()) mb) →
    wp Γ Q X (fidAnaPostResExpr h.scratch_buf hp mv nv uip) m_in := by
  intro mv hnv_le hnv_eq hkin hsemin hm_in hQret
  have hmv_eq : scr0[4214]?.getD 0#32 = mv := (scr_getElem_getD h4214).symm
  have hmv_lo : 256 ≤ mv.toNat := by
    have := fidK6BufOk_mv_lo hok; unfold fkhMaxV at this; rwa [hmv_eq] at this
  have hmv_hi : mv.toNat ≤ 8192 := by
    have := fidK6BufOk_mv_hi hok; unfold fkhMaxV at this; rwa [hmv_eq] at this
  have hfit_0 := fidK6BufOk_fit hok; unfold fkhMaxV at hfit_0; rw [hmv_eq] at hfit_0
  have hbge : 4224 + 47 * mv.toNat ≤ scr0.length := Nat.le_trans (Nat.le_add_right _ _) hfit_0
  have hlin := hkin.1; have h4208 : 4208 < scr_in.length := hlin.symm ▸ k_hdr_lt hbge rfl
  dsimp only [fidAnaPostResExpr]
  refine scr_imm_load_wp (n := 4208) rfl h4208 hm_in ?_
  let nana0 := scr_in[4208]'h4208; have hnana0_gd := (scr_getElem_getD h4208).symm
  refine wp_join_state1 (fun x : Val i32 => x)
    (fun nana m => nana.toNat ≤ mv.toNat ∧
      (AnaPre scr0 confl_cid → nana.toNat = (scr_in[fkhNana]?.getD 0#32).toNat) ∧ m = m_in)
    ?_ (fun J hJ => scr_jnz_ugt
      (fun hgt => head_wp_jump rfl rfl (hJ mv m_in ⟨Nat.le_refl _, fun hpre => by
        have h1 := (hsemin hpre).2.2.2.2.2.2.1
        have hnv_in : (scr_in[fkhNv]?.getD 0#32).toNat = nv.toNat := by
          unfold fkhNv; rw [hkin.2.1 4192 (d_true rfl)]; exact congrArg BitVec.toNat hnv_eq
        rw [hnv_in, fkhNana, hnana0_gd] at h1; change mv.toNat < nana0.toNat at hgt
        exact absurd hgt (Nat.not_lt_of_ge (Nat.le_trans h1 hnv_le)), rfl⟩))
      (fun hle => head_wp_jump rfl rfl
        (hJ nana0 m_in ⟨hle, fun _ => by rw [fkhNana, hnana0_gd], rfl⟩)))
  rintro _ nana m ⟨hnana_le, hnana_sem, rfl⟩
  let unmarkSem (scra : List (BitVec 32)) (ai : BitVec 32) : Prop :=
    AnaPre scr0 confl_cid →
      DefK6ClausesOk scra ∧ DefK6UnitsOk scra ∧ DefK6WatchesOk scra ∧ DefK6TrailOk scra ∧
      DefK6OrigPres scr0 scra ∧ 0 < (scra[fkhLvl]?.getD 0#32).toNat ∧
      nana.toNat ≤ nv.toNat ∧ 1 ≤ (scra[fkhNkl]?.getD 0#32).toNat ∧
      (∀ k < nana.toNat, (scra[4224 + 7 * mv.toNat + k]?.getD 0#32).toNat < nv.toNat) ∧
      (∀ i j, i < j → j < nana.toNat →
        scra[4224 + 7 * mv.toNat + i]?.getD 0#32 ≠ scra[4224 + 7 * mv.toNat + j]?.getD 0#32) ∧
      (∀ v < nv.toNat, (scra[4224 + 6 * mv.toNat + v]?.getD 0#32 &&& 2#32) ≠ 0#32 ↔
        ∃ k, ai.toNat ≤ k ∧ k < nana.toNat ∧ (scra[4224 + 7 * mv.toNat + k]?.getD 0#32).toNat = v) ∧
      ((scra[fkhNres]?.getD 0#32).toNat ≤ 2 * mv.toNat →
        ∀ r < (scra[fkhNres]?.getD 0#32).toNat,
          (scra[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat < (scra[fkhNc]?.getD 0#32).toNat) ∧
      (uip ≠ 0xFFFFFFFF#32 →
        uip.toNat < 2 * nv.toNat ∧
        (scra[4224 + uip.toNat / 2]?.getD 0#32).toNat = (scra[fkhLvl]?.getD 0#32).toNat ∧
        ((scra[fkhNkl]?.getD 0#32).toNat ≤ mv.toNat →
          (∀ k, 1 ≤ k → k < (scra[fkhNkl]?.getD 0#32).toNat →
            let l := (scra[4224 + 8 * mv.toNat + k]?.getD 0#32).toNat
            l < 2 * nv.toNat ∧
            (scra[4224 + l / 2]?.getD 0#32).toNat < (scra[fkhLvl]?.getD 0#32).toNat ∧
            ∃ j < (scra[fkhTrlEnd]?.getD 0#32).toNat,
              (scra[4224 + 5 * mv.toNat + j]?.getD 0#32).toNat = l ^^^ 1) ∧
          ((scra[fkhNres]?.getD 0#32).toNat ≤ 2 * mv.toNat → ∀ β : Nat → Bool,
            (∀ r < (scra[fkhNres]?.getD 0#32).toNat,
              dk6Sat β scra (scra[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat) →
            evalLitVal β uip.toNat = true ∨
            ∃ k, 1 ≤ k ∧ k < (scra[fkhNkl]?.getD 0#32).toNat ∧
              evalLitVal β (scra[4224 + 8 * mv.toNat + k]?.getD 0#32).toNat = true)))
  refine wp_loop_group (ts := [i32])
    (fun rem st ma => ∃ scra : List (BitVec 32), FidAnaInv scr0 mv.toNat scra ∧
      unmarkSem scra st.1 ∧ st.1.toNat ≤ nana.toNat ∧ rem = nana.toNat - st.1.toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scra ⋆ R) ma)
    ?_ (fun L1 hL1 => head_wp_jump rfl rfl (hL1 nana.toNat (0#32, ()) m
      ⟨scr_in, hkin, fun hpre => by
        have hs := hsemin hpre
        have hmv_in : scr_in[fkhMaxV]?.getD 0#32 = mv := by
          unfold fkhMaxV; rw [hkin.2.2.2.2.2.1 4214 (d_true rfl) (d_true rfl), hmv_eq]
        have hnv_in : scr_in[fkhNv]?.getD 0#32 = nv := by
          unfold fkhNv; rw [hkin.2.1 4192 (d_true rfl)]; exact hnv_eq
        have hne := hnana_sem hpre
        rcases hs with
          ⟨hcl, hu, hw, htr, horig, hlvl, hna_le, hnkl, hana_lt, hana_nd, hfl, hres, huip⟩
        rw [hnv_in, ← hne] at hna_le; rw [hmv_in, hnv_in, ← hne] at hana_lt hfl
        rw [hmv_in, ← hne] at hana_nd; rw [hmv_in] at hres; rw [hmv_in, hnv_in] at huip
        exact ⟨hcl, hu, hw, htr, horig, hlvl, hna_le, hnkl, hana_lt, hana_nd,
          fun v hv => ⟨fun h1 => Exists.elim ((hfl v hv).mp h1) fun k hk =>
              ⟨k, Nat.zero_le _, hk.1, hk.2⟩,
            fun h1 => Exists.elim h1 fun k hk => (hfl v hv).mpr ⟨k, hk.2.1, hk.2.2⟩⟩, hres, huip⟩,
        Nat.zero_le _, rfl, hm_in⟩))
  rintro L1 rem1 ⟨ai, ⟨⟩⟩ ma hL1 ⟨scra, hka, hsema, hai_le, hrem1, hma⟩; subst hrem1
  have hla := hka.1
  have hmv_a : scra[fkhMaxV]?.getD 0#32 = mv := by
    unfold fkhMaxV; rw [hka.2.2.2.2.2.1 4214 (d_true rfl) (d_true rfl), hmv_eq]
  have hnv_a : scra[fkhNv]?.getD 0#32 = nv := by
    unfold fkhNv; rw [hka.2.1 4192 (d_true rfl)]; exact hnv_eq
  obtain ⟨hpost_a, hbuf_a⟩ := fidAnaInv_to_post_ok hok h4214 hmv_eq hmv_hi hka
  refine scr_jnz_ult (fun hai_lt => ?_) (fun hai_ge => ?_)
  · change ai.toNat < nana.toNat at hai_lt; have hai_mv := Nat.lt_of_lt_of_le hai_lt hnana_le
    have hai1 := scr_bv32_add1 (n_succ_u32 hai_mv hmv_hi)
    have hai_len : 4224 + 7 * mv.toNat + ai.toNat < scra.length :=
      hla.symm ▸ k_rlen 7 hai_mv hbge rfl
    refine scr_off_load_wp (n := 4224 + 7 * mv.toNat + ai.toNat) (k_roff 7 hai_mv hmv_hi rfl rfl)
      hai_len hma ?_
    let av := scra[4224 + 7 * mv.toNat + ai.toNat]'hai_len
    have hav_gd : scra[4224 + 7 * mv.toNat + ai.toNat]?.getD 0#32 = av :=
      (scr_getElem_getD hai_len).symm
    refine wp_join0 (fun mb => ∃ scrb, FidAnaInv scr0 mv.toNat scrb ∧
        unmarkSem scrb (ai + 1#32) ∧ (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb)
      (fun _ mb hmb => Exists.elim hmb fun scrb hs => head_wp_add rfl rfl <| head_wp_jump rfl rfl
        (hL1 (nana.toNat - (ai + 1#32).toNat) (ai + 1#32, ()) mb
          (hai1 ▸ Nat.sub_lt_sub_left hai_lt (Nat.lt_succ_self _))
          ⟨scrb, hs.1, hs.2.1, hai1 ▸ Nat.succ_le_of_lt hai_lt, rfl, hs.2.2⟩))
      (fun J2 hJ2 => scr_jnz_ult (fun hav_lt => ?_) (fun hav_ge => ?_))
    · change av.toNat < nv.toNat at hav_lt; have hav_mv := Nat.lt_of_lt_of_le hav_lt hnv_le
      have hav_len : 4224 + 6 * mv.toNat + av.toNat < scra.length :=
        hla.symm ▸ k_rlen 6 hav_mv hbge rfl
      have hav_off := k_roff 6 hav_mv hmv_hi rfl rfl
      refine head_wp_add rfl rfl <| scr_ptr_wp (n := 4224 + 6 * mv.toNat + av.toNat) hav_off <|
        scr_off_load_wp (n := 4224 + 6 * mv.toNat + av.toNat) hav_off hav_len hma <|
        head_wp_not_bits rfl <| head_wp_and rfl rfl <|
        scr_store_at_wp (n := 4224 + 6 * mv.toNat + av.toNat) hav_len hma
          fun mb hmb => head_wp_jump rfl rfl (hJ2 mb ?_)
      let fv' := scra[4224 + 6 * mv.toNat + av.toNat]'hav_len &&& ~~~2#32
      let scrb := scra.set (4224 + 6 * mv.toNat + av.toNat) fv'
      have hav_in67 := k_in_r 6 hav_mv
      have hkb : FidAnaInv scr0 mv.toNat scrb := fidAnaInv_eq_set rfl
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.le_add_right _ _, k_rlt 6 9 hav_mv rfl⟩)))) hka
      refine ⟨scrb, hkb, fun hpre => ?_, hmb⟩
      obtain ⟨hcl, hu, hw, htr, horig, hlvl, hna_le, hnkl, hana_lt, hana_nd, hfl, hres, huip⟩ :=
        hsema hpre
      have hcore := dk6_core_of_set_aux (mv := mv.toNat) (idx := 4224 + 6 * mv.toNat + av.toNat)
        (v := fv') (by rw [hmv_a]) hmv_lo (Or.inr (Or.inl hav_in67)) hcl hu hw htr horig
      have hne : ∀ idx, idx ≠ 4224 + 6 * mv.toNat + av.toNat → scrb[idx]? = scra[idx]? :=
        fun _ h => List.getElem?_set_ne h.symm
      refine ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2.1, hcore.2.2.2.2,
        by rw [hne fkhLvl (k_hdr_ne rfl)]; exact hlvl, hna_le,
        by rw [hne fkhNkl (k_hdr_ne rfl)]; exact hnkl,
        fun k hk => by rw [hne _ (k_rne 6 7 hav_mv rfl).symm]; exact hana_lt k hk,
        fun i j hij hj => by
          rw [hne _ (k_rne 6 7 hav_mv rfl).symm, hne _ (k_rne 6 7 hav_mv rfl).symm]
          exact hana_nd i j hij hj, fun v hv => ?_,
        fun hnr r hr => by
          rw [hne fkhNres (k_hdr_ne rfl)] at hnr hr
          rw [hne fkhNc (k_hdr_ne rfl), hne _ (k_rne 6 43 hav_mv rfl).symm]; exact hres hnr r hr,
        fun huip_ne => ?_⟩
      · constructor
        · intro hnz
          by_cases hv_eq : v = av.toNat
          · subst hv_eq
            have hget : scrb[4224 + 6 * mv.toNat + av.toNat]?.getD 0#32 = fv' := by
              dsimp only [scrb]; rw [List.getElem?_set_self hav_len, Option.getD_some]
            rw [hget] at hnz; exact absurd (bv32_clear_bit2 _) hnz
          · rw [hne _ (k_same_ne hv_eq)] at hnz; obtain ⟨k, hk1, hk2, hkeq⟩ := (hfl v hv).mp hnz
            have hkne : k ≠ ai.toNat := fun heq => by
              subst heq; rw [hav_gd] at hkeq; exact hv_eq hkeq.symm
            exact ⟨k, hai1 ▸ Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hk1 hkne.symm), hk2,
              by rw [hne _ (k_rne 6 7 hav_mv rfl).symm]; exact hkeq⟩
        · rintro ⟨k, hk1, hk2, hkeq⟩
          rw [hne _ (k_rne 6 7 hav_mv rfl).symm] at hkeq; rw [hai1] at hk1
          have hv_ne : v ≠ av.toNat := fun heq => by
            subst heq; have hnd := hana_nd ai.toNat k hk1 hk2
            rw [hav_gd] at hnd; exact hnd (BitVec.eq_of_toNat_eq hkeq.symm)
          rw [hne _ (k_same_ne hv_ne)]; exact (hfl v hv).mpr ⟨k, Nat.le_of_succ_le hk1, hk2, hkeq⟩
      · obtain ⟨hu_lt, hu_lv, hu_rest⟩ := huip huip_ne
        have hlv_ne : ∀ w < mv.toNat, 4224 + w ≠ 4224 + 6 * mv.toNat + av.toNat := fun _ hw =>
          Nat.ne_of_lt (Nat.lt_of_lt_of_le (k_r0 6 hw rfl) (Nat.le_add_right _ _))
        refine ⟨hu_lt, by rw [hne fkhLvl (k_hdr_ne rfl),
            hne _ (hlv_ne _ (Nat.lt_of_lt_of_le (n_div2_lt hu_lt) hnv_le))]; exact hu_lv,
          fun hnkl_le => ?_⟩
        rw [hne fkhNkl (k_hdr_ne rfl)] at hnkl_le
        obtain ⟨hkl_p, hent_p⟩ := hu_rest hnkl_le
        refine ⟨fun k hk1 hk2 => by
          dsimp only; rw [hne fkhNkl (k_hdr_ne rfl)] at hk2
          have ⟨h1, h2, j, hj, h3⟩ := hkl_p k hk1 hk2
          have hte_le := Nat.le_trans (hnv_a ▸ htr.1) hnv_le
          rw [hne fkhLvl (k_hdr_ne rfl), hne fkhTrlEnd (k_hdr_ne rfl),
            hne (4224 + 8 * mv.toNat + k) (k_rne 6 8 hav_mv rfl).symm,
            hne _ (hlv_ne _ (Nat.lt_of_lt_of_le (n_div2_lt h1) hnv_le))]
          exact ⟨h1, h2, j, hj, by
            rw [hne _ (k_rne 5 6 (Nat.lt_of_lt_of_le hj hte_le) rfl)]; exact h3⟩,
          fun hnr β hβ => by
            rw [hne fkhNres (k_hdr_ne rfl)] at hnr
            have hβ' : ∀ r < (scra[fkhNres]?.getD 0#32).toNat,
                dk6Sat β scra (scra[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat := fun r hr => by
              have h1 := hβ r (by rw [hne fkhNres (k_hdr_ne rfl)]; exact hr)
              rw [hne _ (k_rne 6 43 hav_mv rfl).symm] at h1
              exact (dk6_sat_of_set_aux (mv := mv.toNat) (idx := 4224 + 6 * mv.toNat + av.toNat)
                (by rw [hmv_a]) hmv_lo (Or.inr (Or.inl hav_in67))).mp h1
            rcases hent_p hnr β hβ' with hl | ⟨k, hk1, hk2, hev⟩
            · exact Or.inl hl
            · exact Or.inr ⟨k, hk1, by rw [hne fkhNkl (k_hdr_ne rfl)]; exact hk2,
                by rw [hne _ (k_rne 6 8 hav_mv rfl).symm]; exact hev⟩⟩
    · change nv.toNat ≤ av.toNat at hav_ge
      refine head_wp_jump rfl rfl (hJ2 ma ⟨scra, hka, fun hpre => ?_, hma⟩)
      have h1 := (hsema hpre).2.2.2.2.2.2.2.2.1 ai.toNat hai_lt; rw [hav_gd] at h1
      exact absurd h1 (Nat.not_lt_of_ge hav_ge)
  · change nana.toNat ≤ ai.toNat at hai_ge
    have hai_eq : ai.toNat = nana.toNat := Nat.le_antisymm hai_le hai_ge
    have hclean : AnaPre scr0 confl_cid → DefK6Inv scra ∧ DefK6OrigPres scr0 scra := fun hpre => by
      obtain ⟨hcl, hu, hw, htr, horig, _, _, _, _, _, hfl, _, _⟩ := hsema hpre
      refine ⟨⟨hbuf_a, hcl, hu, hw, htr, fun v hv => ?_⟩, horig⟩
      rw [hmv_a]; rw [hnv_a] at hv
      by_cases h0 : (scra[4224 + 6 * mv.toNat + v]?.getD 0#32 &&& 2#32) = 0#32
      · exact h0
      · obtain ⟨k, hk1, hk2, _⟩ := (hfl v hv).mp h0
        exact absurd hk2 (Nat.not_lt_of_ge (hai_eq ▸ hk1))
    have hret_false : wp Γ Q X (Expr.ret (rs := [Ty.bool]) (Arg.imm false, ())) ma :=
      head_wp_ret rfl (hQret false scra ma hbuf_a hpost_a
        (fun h1 h2 h3 h4 => hclean ⟨h1, h2, h3, h4⟩) hma)
    have h4210 : 4210 < scra.length := hla.symm ▸ k_hdr_lt hbge rfl
    have h4209 : 4209 < scra.length := hla.symm ▸ k_hdr_lt hbge rfl
    refine scr_imm_load_wp (n := 4210) rfl h4210 hma <|
      scr_imm_load_wp (n := 4209) rfl h4209 hma ?_
    let nres := scra[4210]'h4210; let nkl := scra[4209]'h4209
    have hnres_gd : scra[fkhNres]?.getD 0#32 = nres := (scr_getElem_getD h4210).symm
    have hnkl_gd : scra[fkhNkl]?.getD 0#32 = nkl := (scr_getElem_getD h4209).symm
    refine scr_jnz_eq_imm (fun _ => hret_false) (fun huip_ne => head_wp_shl rfl rfl <|
      scr_jnz_uge (fun _ => hret_false) (fun huip_lt =>
      scr_jnz_ugt (fun _ => hret_false) (fun hnres_hi =>
      scr_jnz_eq_imm (fun _ => hret_false) (fun hnkl_ne0 =>
      scr_jnz_ugt (fun _ => hret_false) (fun hnkl_hi => ?_)))))
    have hnres_hi : nres.toNat ≤ 2 * mv.toNat :=
      scr_bv32_shl1_nat (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hmv_hi) (d_true rfl)) ▸ hnres_hi
    have hnkl_lo := Nat.pos_of_ne_zero fun h0 => hnkl_ne0 (BitVec.eq_of_toNat_eq h0)
    change nkl.toNat ≤ mv.toNat at hnkl_hi
    have h0_mv : 0 < mv.toNat := Nat.lt_of_lt_of_le (d_true rfl) hmv_lo
    have ho8 : (4224#32 + 8#32 * mv).toNat = 4224 + 8 * mv.toNat := by
      have h1 := k_roff 8 (x := 0#32) h0_mv hmv_hi rfl rfl
      rwa [BitVec.add_zero, show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero] at h1
    have ho8_len : 4224 + 8 * mv.toNat < scra.length := by
      have h1 := hla.symm ▸ k_rlen 8 (x := 0) h0_mv hbge rfl; rwa [Nat.add_zero] at h1
    refine scr_ptr_wp (n := 4224 + 8 * mv.toNat) ho8 <|
      scr_store_at_wp (n := 4224 + 8 * mv.toNat) ho8_len hma fun mb0 hmb0 => ?_
    let scrb0 := scra.set (4224 + 8 * mv.toNat) uip
    have h8_in89 := And.intro (Nat.le_refl (4224 + 8 * mv.toNat))
      (by have h1 := k_rlt 8 9 (x := 0) h0_mv rfl; rwa [Nat.add_zero] at h1)
    have hkb0 : FidAnaInv scr0 mv.toNat scrb0 := fidAnaInv_eq_set rfl
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨k_ble 6 8 rfl, h8_in89.2⟩)))) hka
    refine fidAna_jlvl_mtf_wp Γ Fr h hp R Q X scr0 scrb0 confl_cid nv nana nres nkl uip mb0
      hTicks hBt hMtf hWatch hAssign hFr hok h4214 hmv_lo hmv_hi hnv_le hnv_eq hnana_le
      hnres_hi hnkl_lo hnkl_hi hkb0 (fun hpre => ?_) hmb0 hQret
    have ⟨hinva, horiga⟩ := hclean hpre
    obtain ⟨_, _, _, _, _, hlvl, _, _, _, _, _, hres, huip⟩ := hsema hpre
    obtain ⟨hu_lt, hu_lv, hu_rest⟩ := huip huip_ne
    rw [hnkl_gd] at hu_rest; rw [hnres_gd] at hres hu_rest
    obtain ⟨hkl_p, hent_p⟩ := hu_rest hnkl_hi
    have hinv0 := dk6_inv_of_set_kl (mv := mv.toNat) (by rw [hmv_a]) hmv_lo h8_in89
      (fidAnaInv_bufOk hok h4214 hmv_eq hmv_hi hkb0) hinva horiga
    have hne : ∀ idx, idx ≠ 4224 + 8 * mv.toNat → scrb0[idx]? = scra[idx]? :=
      fun _ h => List.getElem?_set_ne h.symm
    have hget0 : scrb0[4224 + 8 * mv.toNat]?.getD 0#32 = uip := by
      dsimp only [scrb0]; rw [List.getElem?_set_self ho8_len, Option.getD_some]
    have hres_ne : ∀ r, 4224 + 43 * mv.toNat + r ≠ 4224 + 8 * mv.toNat := fun _ =>
      Nat.ne_of_gt (Nat.lt_of_lt_of_le h8_in89.2 (k_rge 9 43 rfl))
    refine ⟨hinv0.1, hinv0.2, hu_lt, by rw [hne fkhLvl (k_hdr_ne0 rfl), hne _ (Nat.ne_of_lt
        (k_r0 8 (Nat.lt_of_lt_of_le (n_div2_lt hu_lt) hnv_le) rfl))]; exact hu_lv,
      by rw [hne fkhLvl (k_hdr_ne0 rfl)]; exact hlvl, hget0,
      fun k hk1 hk2 => by
        dsimp only; have ⟨h1, h2, j, hj, h3⟩ := hkl_p k hk1 hk2
        have hte_le := Nat.le_trans (hnv_a ▸ hinva.2.2.2.2.1.1) hnv_le
        rw [hne fkhLvl (k_hdr_ne0 rfl), hne fkhTrlEnd (k_hdr_ne0 rfl),
          hne _ (Nat.ne_of_gt (Nat.lt_add_of_pos_right hk1)),
          hne _ (Nat.ne_of_lt (k_r0 8 (Nat.lt_of_lt_of_le (n_div2_lt h1) hnv_le) rfl))]
        exact ⟨h1, h2, j, hj, by
          rw [hne _ (Nat.ne_of_lt (k_rlt 5 8 (Nat.lt_of_lt_of_le hj hte_le) rfl))]; exact h3⟩,
      fun r hr => by rw [hne fkhNc (k_hdr_ne0 rfl), hne _ (hres_ne r)]; exact hres hnres_hi r hr,
      fun β hβ => by
        have hβ' : ∀ r < nres.toNat,
            dk6Sat β scra (scra[4224 + 43 * mv.toNat + r]?.getD 0#32).toNat := fun r hr => by
          have h1 := hβ r hr; rw [hne _ (hres_ne r)] at h1
          exact (dk6_sat_of_set_aux (mv := mv.toNat) (idx := 4224 + 8 * mv.toNat) (by rw [hmv_a])
            hmv_lo (Or.inr (Or.inr h8_in89))).mp h1
        rcases hent_p hnres_hi β hβ' with hl | ⟨k, hk1, hk2, hev⟩
        · exact ⟨0, hnkl_lo, by rw [Nat.add_zero, hget0]; exact hl⟩
        · exact ⟨k, hk2, by rw [hne _ (Nat.ne_of_gt (Nat.lt_add_of_pos_right hk1))]; exact hev⟩⟩

end LeanQbe.T.Examples.Kissat.Proofs.Definition
