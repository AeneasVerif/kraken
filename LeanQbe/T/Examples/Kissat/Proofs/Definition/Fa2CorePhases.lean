/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa2Helpers
import LeanQbe.T.Examples.Kissat.Proofs.Definition.Fa1Basic
import LeanQbe.T.Examples.Kissat.Proofs.Definition.KittenScrOff
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb

/-!
# Modular FrameCalc Phases for `kissat_def_kitten_core`
(`Proofs.Definition.Fa2CorePhases`)

Splits the trail-traceback loop (`core_phase2_trace_wp`) and Phase-3 active-clause closure
(`core_phase3_clause_wp`) into separate declarations using `KittenScrOff` direct scratch-step
combinators, together with semantic core-unsatisfiability (`CoreTraceSem`, `CorePhase3Sem`,
`dk6_core_inv_of_fidCoreInv`, `dk6_core_unsat_of_phase3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Definition

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Definition
open LeanQbe.T.Examples.Kissat.Ref

/-! ## 1. `FidCoreInv` Store-Step & Semantic Soundness Helpers -/

private theorem core_inv_meta_clear {scr0 scr pk : List (BitVec 32)} {mv nc cid idx : Nat}
    (hmv_eq : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnc_le : nc ≤ 4 * mv) (hik : FidCoreInv scr0 mv nc scr)
    (hcid : cid < nc) (hidx : idx = 4224 + 33 * mv + cid) (hlt : idx < scr.length)
    (hpk : pk = scr.set idx (scr[idx]'hlt &&& ~~~2147483648#32)) :
    FidCoreInv scr0 mv nc pk := by
  subst hidx; rw [hpk]
  have hp' := fa2_km_core_clear_pres (scr[4224 + 33 * mv + cid]'hlt)
  have hg : scr[4224 + 33 * mv + cid]?.getD 0#32 = scr[4224 + 33 * mv + cid]'hlt :=
    fa2_list_getElem?_getD_eq hlt
  exact fidCoreInv_set_meta hmv_eq hnc_le hik hcid
    (by rw [hg]; exact hp'.1) (by rw [hg]; exact hp'.2)

private theorem core_inv_meta_or {scr0 scr pk : List (BitVec 32)} {mv nc cid idx : Nat}
    (hmv_eq : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnc_le : nc ≤ 4 * mv) (hik : FidCoreInv scr0 mv nc scr)
    (hcid : cid < nc) (hidx : idx = 4224 + 33 * mv + cid) (hlt : idx < scr.length)
    (hpk : pk = scr.set idx (scr[idx]'hlt ||| 2147483648#32)) :
    FidCoreInv scr0 mv nc pk := by
  subst hidx; rw [hpk]
  have hp' := fa2_km_core_or_pres (scr[4224 + 33 * mv + cid]'hlt)
  have hg : scr[4224 + 33 * mv + cid]?.getD 0#32 = scr[4224 + 33 * mv + cid]'hlt :=
    fa2_list_getElem?_getD_eq hlt
  exact fidCoreInv_set_meta hmv_eq hnc_le hik hcid
    (by rw [hg]; exact hp'.1) (by rw [hg]; exact hp'.2)

private theorem core_inv_flags {scr0 scr pk : List (BitVec 32)} {mv nc v idx : Nat}
    {val : BitVec 32} (hmv_eq : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hik : FidCoreInv scr0 mv nc scr) (hv : v < mv) (hidx : idx = 4224 + 6 * mv + v)
    (hpk : pk = scr.set idx val) :
    FidCoreInv scr0 mv nc pk := by
  subst hidx; rw [hpk]; exact fidCoreInv_set_flags hmv_eq hik hv val

public theorem core_step_meta_clear {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {scr0 scr pk : List (BitVec 32)} {mv nc cid idx : Nat} {m : Mem 64}
    (hmv_eq : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnc_le : nc ≤ 4 * mv) (hik : FidCoreInv scr0 mv nc scr)
    (hcid : cid < nc) (hidx : idx = 4224 + 33 * mv + cid) (hlt : idx < scr.length)
    (hpk : pk = scr.set idx (scr[idx]'hlt &&& ~~~2147483648#32))
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf pk ⋆ R)) m) :
    FidCoreInv scr0 mv nc pk ∧ (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf pk ⋆ R) m :=
  ⟨core_inv_meta_clear hmv_eq hnc_le hik hcid hidx hlt hpk, by simpa only [sep_assoc] using hm⟩

public theorem core_step_meta_or {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {scr0 scr pk : List (BitVec 32)} {mv nc cid idx : Nat} {m : Mem 64}
    (hmv_eq : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnc_le : nc ≤ 4 * mv) (hik : FidCoreInv scr0 mv nc scr)
    (hcid : cid < nc) (hidx : idx = 4224 + 33 * mv + cid) (hlt : idx < scr.length)
    (hpk : pk = scr.set idx (scr[idx]'hlt ||| 2147483648#32))
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf pk ⋆ R)) m) :
    FidCoreInv scr0 mv nc pk ∧ (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf pk ⋆ R) m :=
  ⟨core_inv_meta_or hmv_eq hnc_le hik hcid hidx hlt hpk, by simpa only [sep_assoc] using hm⟩

public theorem core_step_flags {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop}
    {scr0 scr pk : List (BitVec 32)} {mv nc v idx : Nat} {val : BitVec 32} {m : Mem 64}
    (hmv_eq : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hik : FidCoreInv scr0 mv nc scr) (hv : v < mv) (hidx : idx = 4224 + 6 * mv + v)
    (hpk : pk = scr.set idx val)
    (hm : (Eq (h.At hp) ⋆ (array (t := i32) h.scratch_buf pk ⋆ R)) m) :
    FidCoreInv scr0 mv nc pk ∧ (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf pk ⋆ R) m :=
  ⟨core_inv_flags hmv_eq hik hv hidx hpk, by simpa only [sep_assoc] using hm⟩

public theorem bv32_off_toNat (k : Nat) {mv x : BitVec 32}
    (hfit : 4224 + k * mv.toNat + x.toNat < 2 ^ 32) (hk : k < 2 ^ 32 := by decide) :
    (4224#32 + BitVec.ofNat 32 k * mv + x).toNat = 4224 + k * mv.toNat + x.toNat :=
  scr_off_k_add k hfit hk

/-- Phase-2 trail traceback invariant: any model of core-marked clauses falsifies some marked
level-0 trail entry strictly below `ti`. -/
@[expose] public def CoreTraceSem (scr0 scrt : List (BitVec 32)) (ti : Nat) : Prop :=
  let mv := (scr0[fkhMaxV]?.getD 0#32).toNat
  let nc := (scr0[fkhNc]?.getD 0#32).toNat
  ∀ β : Nat → Bool,
    (∀ c < nc, dk6IsCore scrt c → dk6Sat β scr0 c) →
    ∃ j < ti,
      let tl := (scr0[4224 + 5 * mv + j]?.getD 0#32).toNat
      scr0[4224 + tl / 2]?.getD 0#32 = 0#32 ∧
      (scrt[4224 + 6 * mv + tl / 2]?.getD 0#32 &&& 2#32) ≠ 0#32 ∧
      evalLitVal β (tl ^^^ 1) = true

/-- Phase-3 active-clause closure invariant at backward cursor `cid`. -/
@[expose] public def CorePhase3Sem (scr0 scrc : List (BitVec 32)) (cid : Nat) : Prop :=
  let nc := (scr0[fkhNc]?.getD 0#32).toNat
  (∀ β : Nat → Bool, (∀ c < nc, dk6IsCore scrc c → dk6Sat β scr0 c) → False) ∧
  (∀ c, cid ≤ c → c < nc → dk6IsCore scrc c → dk6IsLrn scr0 c →
    ∀ j < dk6Aux scr0 c, dk6IsCore scrc (dk6Ant scr0 c j))

public theorem bv32_or_bit1_ne0 (x : BitVec 32) : ((x ||| 2#32) &&& 2#32) ≠ 0#32 := by
  intro h0
  have h1 := congrArg (fun v => v.getLsbD 1) h0
  simp at h1

public theorem bv32_or_core_ne0 (x : BitVec 32) :
    ((x ||| 2147483648#32) &&& 0x80000000#32) ≠ 0#32 := by
  intro h0
  have h1 := congrArg (fun v => v.getLsbD 31) h0
  simp at h1

public theorem bv32_clear_bit1_eq0 (x : BitVec 32) : ((x &&& ~~~2#32) &&& 2#32) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true,
    Bool.true_and]
  cases x.getLsbD i <;> cases (2#32 : BitVec 32).getLsbD i <;> rfl

/-- `FidCoreInv` plus clean flags preserves the full `DefK6Inv` and `DefK6OrigPres`. -/
public theorem dk6_core_inv_of_fidCoreInv {scr0 scr : List (BitVec 32)} {mv nc : Nat}
    (hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnc_n : (scr0[fkhNc]?.getD 0#32).toNat = nc)
    (hik : FidCoreInv scr0 mv nc scr) (hinv0 : DefK6Inv scr0)
    (hclean : DefK6FlagsClean scr) :
    DefK6Inv scr ∧ DefK6OrigPres scr0 scr := by
  have hfit := fidK6BufOk_fit hinv0.1; rw [hmv_n] at hfit
  have hmv_lo := fidK6BufOk_mv_lo hinv0.1; rw [hmv_n] at hmv_lo
  have hnc_le := fidK6BufOk_nc_le hinv0.1; rw [hmv_n, hnc_n] at hnc_le
  have hnv_le := hinv0.2.1.1; rw [hmv_n] at hnv_le
  have hte_le := hinv0.2.2.2.2.1.1
  have hnu_le := hinv0.2.2.1.1; rw [hmv_n] at hnu_le
  have hlo : ∀ i < 4224 + 6 * mv, scr[i]? = scr0[i]? :=
    fun i hi => hik.2.2.1 i (by omega) (Or.inl hi)
  have hmid : ∀ i, 4224 + 7 * mv ≤ i → i < 4224 + 33 * mv → scr[i]? = scr0[i]? :=
    fun i h1 h2 => hik.2.2.1 i (by omega) (Or.inr (Or.inl ⟨h1, h2⟩))
  have hhi : ∀ i < scr0.length, 4224 + 37 * mv ≤ i → scr[i]? = scr0[i]? :=
    fun i hlt h1 => hik.2.2.1 i hlt (Or.inr (Or.inr h1))
  have hmv : scr[fkhMaxV]? = scr0[fkhMaxV]? := hlo fkhMaxV (by unfold fkhMaxV; omega)
  have hnv : scr[fkhNv]? = scr0[fkhNv]? := hlo fkhNv (by unfold fkhNv; omega)
  have hnc : scr[fkhNc]? = scr0[fkhNc]? := hlo fkhNc (by unfold fkhNc; omega)
  have honc : scr[fkhOrigNc]? = scr0[fkhOrigNc]? := hlo fkhOrigNc (by unfold fkhOrigNc; omega)
  have hal : scr[fkhAlen]? = scr0[fkhAlen]? := hlo fkhAlen (by unfold fkhAlen; omega)
  have hsz_eq : ∀ c < nc, dk6Sz scr c = dk6Sz scr0 c := fun c hc => by
    dsimp only [dk6Sz, dk6Meta]; rw [hmv, hmv_n, (hik.2.2.2 c hc).1]
  have hlrn_eq : ∀ c < nc, dk6IsLrn scr c ↔ dk6IsLrn scr0 c := fun c hc => by
    dsimp only [dk6IsLrn, dk6Meta]; rw [hmv, hmv_n, (hik.2.2.2 c hc).2]
  have hoff_eq : ∀ c < nc, dk6Off scr c = dk6Off scr0 c := fun c hc => by
    dsimp only [dk6Off]; rw [hmv, hmv_n, hmid _ (by omega) (by omega)]
  have haux_eq : ∀ c < nc, dk6Aux scr c = dk6Aux scr0 c := fun c hc => by
    dsimp only [dk6Aux]; rw [hmv, hmv_n, hhi _ (by omega) (by omega)]
  have hend_eq : ∀ c < nc, dk6End scr c = dk6End scr0 c := fun c hc => by
    dsimp only [dk6End]; rw [hoff_eq c hc, hsz_eq c hc, haux_eq c hc]
    have h1 : (dk6Meta scr c &&& 0x40000000#32) = (dk6Meta scr0 c &&& 0x40000000#32) := by
      dsimp only [dk6Meta]; rw [hmv, hmv_n]; exact (hik.2.2.2 c hc).2
    rw [h1]
  have hlit_eq : ∀ c < nc, ∀ k < dk6Sz scr0 c, dk6Lit scr c k = dk6Lit scr0 c k :=
    fun c hc k hk => by
    have hend_le := (hinv0.2.1.2.2.1 c (by rw [hnc_n]; exact hc)).1
    have hal_le := fidK6BufOk_alen_le hinv0.1
    dsimp only [dk6End] at hend_le
    have hlt : dk6Off scr0 c + k < (scr0[fkhAcap]?.getD 0#32).toNat := by split at hend_le <;> omega
    dsimp only [dk6Lit]; rw [hmv, hmv_n, hoff_eq c hc, hhi _ (by omega) (by omega)]
  have hant_eq : ∀ c < nc, dk6IsLrn scr0 c → ∀ j < dk6Aux scr0 c,
      dk6Ant scr c j = dk6Ant scr0 c j := fun c hc hlrn j hj => by
    have hend_le := (hinv0.2.1.2.2.1 c (by rw [hnc_n]; exact hc)).1
    have hal_le := fidK6BufOk_alen_le hinv0.1
    dsimp only [dk6End] at hend_le
    have hlrn' : (dk6Meta scr0 c &&& 0x40000000#32) ≠ 0#32 := hlrn
    have hite : (if (dk6Meta scr0 c &&& 0x40000000#32) ≠ 0#32 then dk6Aux scr0 c else 0) =
        dk6Aux scr0 c := by split <;> first | rfl | contradiction
    rw [hite] at hend_le
    have hlt : dk6Off scr0 c + dk6Sz scr0 c + j < (scr0[fkhAcap]?.getD 0#32).toNat := by omega
    dsimp only [dk6Ant]; rw [hmv, hmv_n, hoff_eq c hc, hsz_eq c hc, hhi _ (by omega) (by omega)]
  have hsat_eq : ∀ β c, c < nc → (dk6Sat β scr c ↔ dk6Sat β scr0 c) := fun β c hc => by
    dsimp only [dk6Sat]
    constructor <;> rintro ⟨k, hk, hev⟩
    · rw [hsz_eq c hc] at hk; exact ⟨k, hk, by rw [← hlit_eq c hc k hk]; exact hev⟩
    · exact ⟨k, by rw [hsz_eq c hc]; exact hk, by rw [hlit_eq c hc k hk]; exact hev⟩
  have hcl : DefK6ClausesOk scr :=
    ⟨by rw [hnv, hmv]; exact hinv0.2.1.1, by rw [honc, hnc]; exact hinv0.2.1.2.1,
      fun c hc => by
        rw [hnc, hnc_n] at hc
        have h0 := hinv0.2.1.2.2.1 c (by rw [hnc_n]; exact hc)
        refine ⟨by rw [hend_eq c hc, hal]; exact h0.1,
          fun k hk => by rw [hsz_eq c hc] at hk; rw [hlit_eq c hc k hk, hnv]; exact h0.2.1 k hk,
          by rw [honc, hlrn_eq c hc]; exact h0.2.2.1,
          fun hlrn => by
            rw [hlrn_eq c hc] at hlrn
            have ha0 := h0.2.2.2 hlrn
            refine ⟨fun j hj => by
                rw [haux_eq c hc] at hj; rw [hant_eq c hc hlrn j hj]; exact ha0.1 j hj,
              fun β hβ => (hsat_eq β c hc).mpr (ha0.2 β fun j hj => by
                have hltj := Nat.lt_trans (ha0.1 j hj) hc
                have h1 := hβ j (by rw [haux_eq c hc]; exact hj)
                rw [hant_eq c hc hlrn j hj] at h1
                exact (hsat_eq β _ hltj).mp h1)⟩⟩,
      fun c1 c2 h12 h2 => by
        rw [hnc, hnc_n] at h2
        rw [hend_eq c1 (Nat.lt_trans h12 h2), hoff_eq c2 h2]
        exact hinv0.2.1.2.2.2 c1 c2 h12 (by rw [hnc_n]; exact h2)⟩
  have hu : DefK6UnitsOk scr :=
    ⟨by rw [hlo fkhNunits (by unfold fkhNunits; omega), hmv]; exact hinv0.2.2.1.1,
      fun ui hui => by
        rw [hlo fkhNunits (by unfold fkhNunits; omega)] at hui
        have h0 := hinv0.2.2.1.2 ui hui
        rw [hmv, hmv_n, hnc, hhi _ (by omega) (by omega)]
        rw [hmv_n] at h0
        refine ⟨h0.1, ?_⟩
        rw [hsz_eq _ (by rw [← hnc_n]; exact h0.1)]; exact h0.2⟩
  have hw : DefK6WatchesOk scr :=
    let ⟨chs, hch⟩ := hinv0.2.2.2.1
    ⟨chs, dk6_watches_congr hmv hnv (by rw [hnc]; exact Nat.le_refl _)
      (fun _ _ => by rw [hmv_n]; exact ⟨hmid _ (by omega) (by omega), hhi _ (by omega) (by omega)⟩)
      (fun _ _ => by
        rw [hmv_n, hnc_n] at *
        exact ⟨hmid _ (by omega) (by omega), hmid _ (by omega) (by omega)⟩)
      (fun c hc => by
        rw [hnc_n] at hc
        exact ⟨hsz_eq c hc, fun hge => ⟨hlit_eq c hc 0 (by omega), hlit_eq c hc 1 (by omega)⟩⟩)
      hch⟩
  have htr : DefK6TrailOk scr :=
    dk6_trail_congr hmv hnv (by rw [hnc]; exact Nat.le_refl _)
      (hlo fkhLvl (by unfold fkhLvl; omega)) (hlo fkhTrlEnd (by unfold fkhTrlEnd; omega))
      (hlo fkhIncons (by unfold fkhIncons; omega))
      (fun _ _ => by rw [hmv_n]; exact ⟨hlo _ (by omega), hlo _ (by omega)⟩)
      (fun _ _ => by rw [hmv_n]; exact hlo _ (by omega))
      (fun _ _ => by rw [hmv_n]; exact hmid _ (by omega) (by omega))
      (fun c hc => by
        rw [hnc_n] at hc
        exact ⟨hsz_eq c hc, fun j hj => ⟨j, hj, hlit_eq c hc j hj⟩,
          fun l ⟨m, hm, hlm⟩ =>
            ⟨m, by rw [hsz_eq c hc]; exact hm, by rw [hlit_eq c hc m hm]; exact hlm⟩⟩)
      hinv0.2.2.2.2.1
  refine ⟨⟨hik.1, hcl, hu, hw, htr, hclean⟩,
    ⟨honc, hmv, fun c hc => by
      have hc_nc : c < nc := by have := hinv0.2.1.2.1; rw [hnc_n] at this; omega
      exact ⟨haux_eq c hc_nc, hsz_eq c hc_nc, fun k hk => ⟨k, by rw [hsz_eq c hc_nc]; exact hk,
        hlit_eq c hc_nc k hk⟩⟩⟩⟩

/-- Strong-induction soundness of Phase 3: closed core clauses imply `DefK6CoreUnsat`. -/
public theorem dk6_core_unsat_of_phase3 {scr0 scrf : List (BitVec 32)} {mv nc : Nat}
    (hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv)
    (hnc_n : (scr0[fkhNc]?.getD 0#32).toNat = nc)
    (hik : FidCoreInv scr0 mv nc scrf) (hinv0 : DefK6Inv scr0)
    (hsem : CorePhase3Sem scr0 scrf 0) :
    DefK6CoreUnsat scrf := by
  intro β hβ_orig
  have hfit := fidK6BufOk_fit hinv0.1; rw [hmv_n] at hfit
  have hmv_lo := fidK6BufOk_mv_lo hinv0.1; rw [hmv_n] at hmv_lo
  have hnc_le := fidK6BufOk_nc_le hinv0.1; rw [hmv_n, hnc_n] at hnc_le
  have hlo : ∀ i < 4224 + 6 * mv, scrf[i]? = scr0[i]? :=
    fun i hi => hik.2.2.1 i (by omega) (Or.inl hi)
  have hmid : ∀ i, 4224 + 7 * mv ≤ i → i < 4224 + 33 * mv → scrf[i]? = scr0[i]? :=
    fun i h1 h2 => hik.2.2.1 i (by omega) (Or.inr (Or.inl ⟨h1, h2⟩))
  have hhi : ∀ i < scr0.length, 4224 + 37 * mv ≤ i → scrf[i]? = scr0[i]? :=
    fun i hlt h1 => hik.2.2.1 i hlt (Or.inr (Or.inr h1))
  have hmv : scrf[fkhMaxV]? = scr0[fkhMaxV]? := hlo fkhMaxV (by unfold fkhMaxV; omega)
  have honc : scrf[fkhOrigNc]? = scr0[fkhOrigNc]? := hlo fkhOrigNc (by unfold fkhOrigNc; omega)
  have hsat_orig :
      ∀ c < (scr0[fkhOrigNc]?.getD 0#32).toNat, dk6IsCore scrf c → dk6Sat β scr0 c := by
    intro c hc hcore
    have hsat_f := hβ_orig c (by rw [honc]; exact hc) hcore
    have hc_nc : c < nc := by have := hinv0.2.1.2.1; rw [hnc_n] at this; omega
    have hsz : dk6Sz scrf c = dk6Sz scr0 c := by
      dsimp only [dk6Sz, dk6Meta]; rw [hmv, hmv_n, (hik.2.2.2 c hc_nc).1]
    have hoff : dk6Off scrf c = dk6Off scr0 c := by
      dsimp only [dk6Off]; rw [hmv, hmv_n, hmid _ (by omega) (by omega)]
    obtain ⟨k, hk, hev⟩ := hsat_f
    rw [hsz] at hk
    have hend_le := (hinv0.2.1.2.2.1 c (by rw [hnc_n]; exact hc_nc)).1
    have hal_le := fidK6BufOk_alen_le hinv0.1
    dsimp only [dk6End] at hend_le
    have hlt : dk6Off scr0 c + k < (scr0[fkhAcap]?.getD 0#32).toNat := by split at hend_le <;> omega
    refine ⟨k, hk, ?_⟩
    dsimp only [dk6Lit] at hev ⊢
    rw [hmv, hmv_n, hoff, hhi _ (by omega) (by omega)] at hev
    rwa [hmv_n]
  have hall : ∀ n, ∀ c < n, c < nc → dk6IsCore scrf c → dk6Sat β scr0 c := by
    intro n
    induction n with
    | zero => intro c hc; exact absurd hc (Nat.not_lt_zero _)
    | succ n ih =>
      intro c hc_n hc_nc hcore
      by_cases hlt_o : c < (scr0[fkhOrigNc]?.getD 0#32).toNat
      · exact hsat_orig c hlt_o hcore
      · have hcl_c := hinv0.2.1.2.2.1 c (by rw [hnc_n]; exact hc_nc)
        have hlrn : dk6IsLrn scr0 c := by
          by_cases hl : dk6IsLrn scr0 c
          · exact hl
          · exact absurd (hcl_c.2.2.1.mpr hl) hlt_o
        have ⟨hant_lt, hent⟩ := hcl_c.2.2.2 hlrn
        refine hent β (fun j hj => ?_)
        have ha_lt := hant_lt j hj
        have ha_core := hsem.2 c (Nat.zero_le _) (by rw [hnc_n]; exact hc_nc) hcore hlrn j hj
        exact ih (dk6Ant scr0 c j) (by omega) (by omega) ha_core
  exact hsem.1 β (fun c hc hcore =>
    hall nc c (by rw [hnc_n] at hc; exact hc) (by rw [hnc_n] at hc; exact hc) hcore)

/-! ## 2. Compact C0 Scratch-Array Sub-AST Combinators -/

@[reducible, expose] public noncomputable def fa2ScrPtr {ts : List Ty} (pScr : Val i64)
    (idx : Val i32)
    (k : Val i64 → Expr Val Cont ts) : Expr Val Cont ts :=
  Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var idx, ()) } fun p1 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p1.fst, Arg.imm 4, ()) } fun p2 =>
  Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var pScr, Arg.var p2.fst, ()) } fun p3 => k p3.fst

@[reducible, expose] public noncomputable def fa2ScrOffPtr {ts : List Ty} (pScr : Val i64)
    (base idx : Val i32) (k : Val i64 → Expr Val Cont ts) : Expr Val Cont ts :=
  Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
              args := (Arg.var base, Arg.var idx, ()) } fun p =>
  fa2ScrPtr pScr p.fst k

/-! ## 3. Phase 2 Trail Traceback & Flag-Clear Sub-WP -/

/-- Extracted C0 `Expr` for `kissat_def_kitten_core` Phase 2 trail traceback + `flags & 2` clear. -/
@[expose] public noncomputable def corePhase2TraceExpr (pScr : BitVec 64)
    (mv nc nv acap ti0 : BitVec 32) (J2 : Cont [i32]) : Expr Val Cont [] :=
  let o_rsn : BitVec 32 := 4224 + mv
  let o_trl : BitVec 32 := 4224 + 5 * mv
  let o_flags : BitVec 32 := 4224 + 6 * mv
  let o_cl_off : BitVec 32 := 4224 + 29 * mv
  let o_cl_meta : BitVec 32 := 4224 + 33 * mv
  let o_arena : BitVec 32 := 4224 + 47 * mv
  Expr.group (sig := [[i32]]) (fun Js_4 =>
    Blocks.cons (fun p_44 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool (by decide),
                  args := (Arg.var p_44.fst, Arg.imm 0, ()) } fun p_45 =>
      Expr.jnz (Arg.var p_45.fst)
        (Expr.let_ { sig := [i32, i32], code := OpCode.sub i32,
                     args := (Arg.var p_44.fst, Arg.imm 1, ()) } fun p_46 =>
         fa2ScrOffPtr pScr o_trl p_46.fst fun p_50 =>
         Expr.load i32 (Arg.var p_50) fun ld_10 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                     args := (Arg.var ld_10, Arg.imm 1, ()) } fun p_51 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool (by decide),
                     args := (Arg.var p_51.fst, Arg.var nv, ()) } fun p_52 =>
         Expr.jnz (Arg.var p_52.fst) (Expr.jump Js_4.fst (Arg.var p_46.fst, ()))
           (fa2ScrOffPtr pScr o_flags p_51.fst fun p_56 =>
            Expr.load i32 (Arg.var p_56) fun ld_11 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                        args := (Arg.var ld_11, Arg.imm 2, ()) } fun p_57 =>
            Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool (by decide),
                        args := (Arg.var p_57.fst, Arg.imm 0, ()) } fun p_58 =>
            Expr.jnz (Arg.var p_58.fst) (Expr.jump Js_4.fst (Arg.var p_46.fst, ()))
              (fa2ScrOffPtr pScr o_flags p_51.fst fun p_62 =>
               fa2ScrOffPtr pScr o_flags p_51.fst fun p_66 =>
               Expr.load i32 (Arg.var p_66) fun ld_12 =>
               Expr.let_ { sig := [i32], code := OpCode.not i32,
                           args := (Arg.imm 2, ()) } fun p_67 =>
               Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                           args := (Arg.var ld_12, Arg.var p_67.fst, ()) } fun p_68 =>
               Expr.store (Arg.var p_68.fst) (Arg.var p_62)
                 (fa2ScrOffPtr pScr o_rsn p_51.fst fun p_r =>
                  Expr.load i32 (Arg.var p_r) fun ld_13 =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.uge i32 Ty.bool
                                (by decide), args := (Arg.var ld_13, Arg.var nc, ()) } fun p =>
                  Expr.jnz (Arg.var p.fst) (Expr.jump Js_4.fst (Arg.var p_46.fst, ()))
                    (fa2ScrOffPtr pScr o_cl_meta ld_13 fun p_m =>
                     fa2ScrOffPtr pScr o_cl_meta ld_13 fun p_m2 =>
                     Expr.load i32 (Arg.var p_m2) fun ld_14 =>
                     Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                                 args := (Arg.var ld_14, Arg.imm 2147483648, ()) } fun p_73 =>
                     Expr.store (Arg.var p_73.fst) (Arg.var p_m)
                       (fa2ScrOffPtr pScr o_cl_off ld_13 fun p_o =>
                        Expr.load i32 (Arg.var p_o) fun ld_15 =>
                        fa2ScrOffPtr pScr o_cl_meta ld_13 fun p_m3 =>
                        Expr.load i32 (Arg.var p_m3) fun ld_16 =>
                        Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                                    args := (Arg.var ld_16, Arg.imm 65535, ()) } fun p =>
                        Expr.group (sig := [[]]) (fun _ =>
                          Blocks.cons (fun _ => Expr.jump Js_4.fst (Arg.var p_46.fst, ()))
                            Blocks.nil) fun Js =>
                        Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                    args := (Arg.var ld_15, Arg.var p.fst, ()) } fun p_74 =>
                        Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ule i32 Ty.bool
                                      (by decide),
                                    args := (Arg.var p_74.fst, Arg.var acap, ()) } fun p_75 =>
                        Expr.jnz (Arg.var p_75.fst)
                          (Expr.group (sig := [[i32]]) (fun Js_5 =>
                             Blocks.cons (fun p_76 =>
                               Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32
                                             Ty.bool (by decide),
                                           args := (Arg.var p_76.fst, Arg.var p.fst, ()) } fun p =>
                               Expr.jnz (Arg.var p.fst)
                                 (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                              args := (Arg.var o_arena, Arg.var ld_15, ()) }
                                    fun pa =>
                                  fa2ScrOffPtr pScr pa.fst p_76.fst fun pa2 =>
                                  Expr.load i32 (Arg.var pa2) fun ld_17 =>
                                  Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                                              args := (Arg.var ld_17, Arg.imm 1, ()) } fun p =>
                                  Expr.group (sig := [[]]) (fun _ =>
                                    Blocks.cons (fun _ =>
                                      Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                                                  args := (Arg.var p_76.fst, Arg.imm 1, ()) }
                                        fun p =>
                                      Expr.jump Js_5.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
                                  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32
                                                Ty.bool (by decide),
                                              args := (Arg.var p.fst, Arg.var nv, ()) } fun p_77 =>
                                  Expr.jnz (Arg.var p_77.fst)
                                    (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32
                                                   Ty.bool (by decide),
                                                 args := (Arg.var p.fst, Arg.var p_51.fst, ()) }
                                       fun p_78 =>
                                     Expr.jnz (Arg.var p_78.fst)
                                       (fa2ScrOffPtr pScr o_flags p.fst fun p_82 =>
                                        fa2ScrOffPtr pScr o_flags p.fst fun p_83 =>
                                        Expr.load i32 (Arg.var p_83) fun ld =>
                                        Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                                                    args := (Arg.var ld, Arg.imm 2, ()) } fun p =>
                                        Expr.store (Arg.var p.fst) (Arg.var p_82)
                                          (Expr.jump Js.fst ()))
                                       (Expr.jump Js.fst ()))
                                    (Expr.jump Js.fst ()))
                                 (Expr.jump Js.fst ())) Blocks.nil) fun Js =>
                           Expr.jump Js.fst (Arg.imm 0, ()))
                          (Expr.jump Js.fst ())))))))
        (Expr.group (sig := [[i32]]) (fun Js_5 =>
           Blocks.cons (fun p =>
             Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                         args := (Arg.var p.fst, Arg.var nv, ()) } fun p_46 =>
             Expr.jnz (Arg.var p_46.fst)
               (fa2ScrOffPtr pScr o_flags p.fst fun p_50 =>
                fa2ScrOffPtr pScr o_flags p.fst fun p_54 =>
                Expr.load i32 (Arg.var p_54) fun ld =>
                Expr.let_ { sig := [i32], code := OpCode.not i32,
                            args := (Arg.imm 2, ()) } fun p_55 =>
                Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                            args := (Arg.var ld, Arg.var p_55.fst, ()) } fun p_56 =>
                Expr.store (Arg.var p_56.fst) (Arg.var p_50)
                  (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                               args := (Arg.var p.fst, Arg.imm 1, ()) } fun p =>
                   Expr.jump Js_5.fst (Arg.var p.fst, ())))
               (Expr.jump J2 (Arg.var p.fst, ()))) Blocks.nil) fun Js =>
         Expr.jump Js.fst (Arg.imm 0, ()))) Blocks.nil) fun Js =>
  Expr.jump Js.fst (Arg.var ti0, ())

/-- Inner literal-marking loop inside `corePhase2TraceExpr`. -/
@[expose] public noncomputable def coreTraceMarkExpr (pScr : BitVec 64)
    (mv nv v roff rsz : BitVec 32) (Jc : Cont []) : Expr Val Cont [] :=
  let o_flags : BitVec 32 := 4224 + 6 * mv
  let o_arena : BitVec 32 := 4224 + 47 * mv
  Expr.group (sig := [[i32]]) (fun Js_5 =>
    Blocks.cons (fun p_76 =>
      Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                  args := (Arg.var p_76.fst, Arg.var rsz, ()) } fun p =>
      Expr.jnz (Arg.var p.fst)
        (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                     args := (Arg.var o_arena, Arg.var roff, ()) } fun pa =>
         fa2ScrOffPtr pScr pa.fst p_76.fst fun pa2 =>
         Expr.load i32 (Arg.var pa2) fun ld_17 =>
         Expr.let_ { sig := [i32, i32], code := OpCode.lshr i32,
                     args := (Arg.var ld_17, Arg.imm 1, ()) } fun p =>
         Expr.group (sig := [[]]) (fun _ =>
           Blocks.cons (fun _ =>
             Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                         args := (Arg.var p_76.fst, Arg.imm 1, ()) } fun p =>
             Expr.jump Js_5.fst (Arg.var p.fst, ())) Blocks.nil) fun Js =>
         Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                     args := (Arg.var p.fst, Arg.var nv, ()) } fun p_77 =>
         Expr.jnz (Arg.var p_77.fst)
           (Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
                        args := (Arg.var p.fst, Arg.var v, ()) } fun p_78 =>
            Expr.jnz (Arg.var p_78.fst)
              (fa2ScrOffPtr pScr o_flags p.fst fun p_82 =>
               fa2ScrOffPtr pScr o_flags p.fst fun p_83 =>
               Expr.load i32 (Arg.var p_83) fun ld =>
               Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                           args := (Arg.var ld, Arg.imm 2, ()) } fun p =>
               Expr.store (Arg.var p.fst) (Arg.var p_82) (Expr.jump Js.fst ()))
              (Expr.jump Js.fst ()))
           (Expr.jump Js.fst ()))
        (Expr.jump Jc ())) Blocks.nil) fun Js =>
  Expr.jump Js.fst (Arg.imm 0, ())

private theorem core_trace_mark_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop}
    {scr0 scrb : List (BitVec 32)} {mv nc nv acap v roff rsz : BitVec 32}
    {Jc : Cont []} {mb : Mem 64}
    (hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (hnv_le : nv.toNat ≤ mv.toNat)
    (hfit : 4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length)
    (hlt_cap : scr0.length < 2 ^ 30)
    (hrsz_le : rsz.toNat ≤ 65535) (hbnd : roff.toNat + rsz.toNat ≤ acap.toNat)
    (hikb : FidCoreInv scr0 mv.toNat nc.toNat scrb)
    (hmb : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrb ⋆ R) mb)
    (hJc : ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
      FidCoreInv scr0 mv.toNat nc.toNat scr' →
      (∀ c < nc.toNat, dk6IsCore scr' c ↔ dk6IsCore scrb c) →
      (∀ u < mv.toNat, (scrb[4224 + 6 * mv.toNat + u]?.getD 0#32 &&& 2#32) ≠ 0#32 →
        (scr'[4224 + 6 * mv.toNat + u]?.getD 0#32 &&& 2#32) ≠ 0#32) →
      (∀ k < rsz.toNat,
        let lv := (scr0[4224 + 47 * mv.toNat + roff.toNat + k]?.getD 0#32).toNat / 2
        lv < nv.toNat → lv ≠ v.toNat →
        (scr'[4224 + 6 * mv.toNat + lv]?.getD 0#32 &&& 2#32) ≠ 0#32) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Jc () m') :
    wp Γ Q X (coreTraceMarkExpr h.scratch_buf mv nv v roff rsz Jc) mb := by
  let MarkInv (k : BitVec 32) (scr : List (BitVec 32)) (m : Mem 64) : Prop :=
    FidCoreInv scr0 mv.toNat nc.toNat scr ∧
    (∀ c < nc.toNat, dk6IsCore scr c ↔ dk6IsCore scrb c) ∧
    (∀ u < mv.toNat, (scrb[4224 + 6 * mv.toNat + u]?.getD 0#32 &&& 2#32) ≠ 0#32 →
      (scr[4224 + 6 * mv.toNat + u]?.getD 0#32 &&& 2#32) ≠ 0#32) ∧
    (∀ j < k.toNat,
      let lv := (scr0[4224 + 47 * mv.toNat + roff.toNat + j]?.getD 0#32).toNat / 2
      lv < nv.toNat → lv ≠ v.toNat →
      (scr[4224 + 6 * mv.toNat + lv]?.getD 0#32 &&& 2#32) ≠ 0#32) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m
  dsimp only [coreTraceMarkExpr, fa2ScrOffPtr, fa2ScrPtr]
  refine wp_while_state1 (α := BitVec 32 × List (BitVec 32))
    (fun st => st.1) (fun st => rsz.toNat - st.1.toNat)
    (fun st mj => st.1.toNat ≤ rsz.toNat ∧ MarkInv st.1 st.2 mj)
    (fun _ hLj => head_wp_jump rfl rfl (hLj (0#32, scrb) mb ⟨Nat.zero_le _, hikb,
      fun _ _ => Iff.rfl, fun _ _ h => h, fun _ h => absurd h (Nat.not_lt_zero _), hmb⟩)) ?_
  rintro _ ⟨k, scrk⟩ mk ⟨hk_le, hikk, hcore_k, hmono_k, hmk_k, hmk⟩ hLj
  dsimp only at hk_le hikk hcore_k hmono_k hmk_k hmk hLj
  rw [Blocks.get_here]; dsimp only
  have hlk : scrk.length = scr0.length := hikk.2.1
  refine scr_jnz_ult (fun hk_lt => ?_) (fun hk_ge =>
    head_wp_jump rfl rfl (hJc scrk mk hikk hcore_k hmono_k
      (fun j hj => hmk_k j (by omega)) hmk))
  have hk1 : (k + 1#32).toNat = k.toNat + 1 := scr_bv32_add1 (by omega)
  refine scr_add2_load_wp (scr_off_k_add2 47 (by omega)) (by omega) hmk ?_
  refine head_wp_lshr_imm (va := scrk[4224 + 47 * mv.toNat + roff.toNat + k.toNat]'(by omega))
    (c := 1) rfl rfl ?_; dsimp only
  generalize hlv_def : scrk[4224 + 47 * mv.toNat + roff.toNat + k.toNat]'(by omega) >>> 1 = lv_bv
  have hlv_eq : lv_bv.toNat =
      (scr0[4224 + 47 * mv.toNat + roff.toNat + k.toNat]?.getD 0#32).toNat / 2 := by
    rw [← hlv_def, scr_bv32_lshr1_nat]
    have har := hikk.2.2.1 (4224 + 47 * mv.toNat + roff.toNat + k.toNat) (by omega)
      (Or.inr (Or.inr (by omega)))
    rw [← har, List.getElem?_eq_getElem (by omega), Option.getD_some]
  refine wp_join0 (fun ms => ∃ scrs, MarkInv (k + 1#32) scrs ms)
    (fun _ ms ⟨scrs, hinv_s⟩ => by
      rw [Blocks.get_here]
      refine head_wp_add rfl rfl ?_
      exact head_wp_jump rfl rfl (hLj (k + 1#32, scrs) ms (by dsimp only; rw [hk1]; omega)
        ⟨by dsimp only; rw [hk1]; omega, hinv_s⟩))
    (fun _ hJs => ?_)
  refine scr_jnz_ult (fun hlv_lt => ?_) (fun hlv_ge => head_wp_jump rfl rfl (hJs mk ⟨scrk,
    hikk, hcore_k, hmono_k, fun j hj h1 h2 => by
      rw [hk1] at hj
      by_cases hjk : j < k.toNat
      · exact hmk_k j hjk h1 h2
      · have hjeq : j = k.toNat := by omega
        subst hjeq; rw [← hlv_eq] at h1; change nv.toNat ≤ lv_bv.toNat at hlv_ge; omega, hmk⟩))
  refine scr_jnz_ne (fun hlv_ne => ?_) (fun hlv_v => head_wp_jump rfl rfl (hJs mk ⟨scrk,
    hikk, hcore_k, hmono_k, fun j hj h1 h2 => by
      rw [hk1] at hj
      by_cases hjk : j < k.toNat
      · exact hmk_k j hjk h1 h2
      · have hjeq : j = k.toNat := by omega
        subst hjeq; rw [← hlv_eq] at h2; exact absurd (congrArg BitVec.toNat hlv_v) h2, hmk⟩))
  refine scr_off_or_store_wp (scr_off_k_add 6 (by omega)) (by omega) hmk fun m' hm' =>
    head_wp_jump rfl rfl (hJs m' ⟨_, fidCoreInv_set_flags hmv_n hikk (by omega) _, ?_, ?_, ?_, hm'⟩)
  · intro c hc
    have hmv_k : (scrk[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
      rw [hikk.2.2.1 fkhMaxV (by unfold fkhMaxV; omega) (Or.inl (by unfold fkhMaxV; omega)), hmv_n]
    have hmv_s : ∀ val,
        ((scrk.set (4224 + 6 * mv.toNat + lv_bv.toNat) val)[fkhMaxV]?.getD 0#32).toNat =
        mv.toNat := fun _ => by rw [List.getElem?_set_ne (by unfold fkhMaxV; omega), hmv_k]
    dsimp only [dk6IsCore, dk6Meta] at hcore_k ⊢
    rw [hmv_s, List.getElem?_set_ne (by omega), ← hmv_k]
    exact hcore_k c hc
  · intro u hu hnz
    by_cases huv : u = lv_bv.toNat
    · subst huv
      rw [List.getElem?_set_self (by omega), Option.getD_some]
      exact bv32_or_bit1_ne0 _
    · rw [List.getElem?_set_ne (by omega)]; exact hmono_k u hu hnz
  · intro j hj
    dsimp only
    intro h1 h2
    rw [hk1] at hj
    by_cases hjk : j < k.toNat
    · by_cases hsame :
          (scr0[4224 + 47 * mv.toNat + roff.toNat + j]?.getD 0#32).toNat / 2 = lv_bv.toNat
      · rw [hsame, List.getElem?_set_self (by omega), Option.getD_some]; exact bv32_or_bit1_ne0 _
      · rw [List.getElem?_set_ne (by omega)]; exact hmk_k j hjk h1 h2
    · have hjeq : j = k.toNat := by omega
      subst hjeq; rw [← hlv_eq, List.getElem?_set_self (by omega), Option.getD_some]
      exact bv32_or_bit1_ne0 _

/-- FrameCalc WP proof for Phase 2 trail traceback + `flags & 2` clear. -/
public theorem core_phase2_trace_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop}
    {scr0 scrm : List (BitVec 32)} {mv nc nv acap ti0 : BitVec 32}
    {J2 : Cont [i32]} {mm : Mem 64}
    (hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat)
    (hnc_n : (scr0[fkhNc]?.getD 0#32).toNat = nc.toNat)
    (hnv_n : (scr0[fkhNv]?.getD 0#32).toNat = nv.toNat)
    (hac_n : (scr0[fkhAcap]?.getD 0#32).toNat = acap.toNat)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (hnc_le : nc.toNat ≤ 4 * mv.toNat) (hnv_le : nv.toNat ≤ mv.toNat)
    (hfit : 4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length)
    (hlt_cap : scr0.length < 2 ^ 30)
    (hti0 : ti0.toNat ≤ mv.toNat) (hikm : FidCoreInv scr0 mv.toNat nc.toNat scrm)
    (hsemm : DefK6Inv scr0 → scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      ti0.toNat = (scr0[fkhTrlEnd]?.getD 0#32).toNat ∧ CoreTraceSem scr0 scrm ti0.toNat)
    (hmm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrm ⋆ R) mm)
    (hJ2 : ∀ (x : BitVec 32) (scrf : List (BitVec 32)) (mf : Mem 64),
      FidCoreInv scr0 mv.toNat nc.toNat scrf →
      DefK6FlagsClean scrf →
      (DefK6Inv scr0 → scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
        ∀ β : Nat → Bool, (∀ c < nc.toNat, dk6IsCore scrf c → dk6Sat β scr0 c) → False) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrf ⋆ R) mf → J2 (x, ()) mf) :
    wp Γ Q X (corePhase2TraceExpr h.scratch_buf mv nc nv acap ti0 J2) mm := by
  let TraceMem (ti : BitVec 32) (scr : List (BitVec 32)) (m : Mem 64) : Prop :=
    FidCoreInv scr0 mv.toNat nc.toNat scr ∧
    (DefK6Inv scr0 → scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      ti.toNat ≤ (scr0[fkhTrlEnd]?.getD 0#32).toNat ∧ CoreTraceSem scr0 scr ti.toNat) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m
  dsimp only [corePhase2TraceExpr, fa2ScrOffPtr, fa2ScrPtr]
  refine wp_while_state1 (α := BitVec 32 × List (BitVec 32))
    (fun st => st.1) (fun st => st.1.toNat)
    (fun st mt => st.1.toNat ≤ mv.toNat ∧ TraceMem st.1 st.2 mt)
    (fun _ hLt => head_wp_jump rfl rfl (hLt (ti0, scrm) mm ⟨hti0, hikm,
      fun hi hinc => let ⟨he, hs⟩ := hsemm hi hinc; ⟨Nat.le_of_eq he, hs⟩, hmm⟩)) ?_
  rintro Jt ⟨ti, scrt⟩ mt ⟨hti_le, hikt, hsemt, hmt⟩ hLt
  dsimp only at hti_le hikt hsemt hmt hLt
  rw [Blocks.get_here]; dsimp only
  have hlt_t : scrt.length = scr0.length := hikt.2.1
  refine scr_jnz_ugt_imm (fun hti_pos => ?_) (fun hti_zero => ?_)
  · refine head_wp_sub (va := ti) (vb := 1#32) rfl rfl ?_; dsimp only
    have hti1 : (ti - 1#32).toNat = ti.toNat - 1 := scr_bv32_sub1 hti_pos
    have hstep_t : ∀ scr' m', TraceMem (ti - 1#32) scr' m' →
        wp Γ Q X (.jump Jt (Arg.var (ti - 1#32), ())) m' := fun scr' m' hcm =>
      head_wp_jump rfl rfl (hLt (ti - 1#32, scr') m' (by dsimp only; rw [hti1]; omega)
        ⟨by dsimp only; rw [hti1]; omega, hcm⟩)
    refine scr_off_load_wp (scr_off_k_add 5 (by omega)) (by omega) hmt ?_
    refine head_wp_lshr_imm (va := scrt[4224 + 5 * mv.toNat + (ti - 1#32).toNat]'(by omega))
      (c := 1) rfl rfl ?_; dsimp only
    have htl_eq : scrt[4224 + 5 * mv.toNat + (ti - 1#32).toNat]'(by omega) =
        scr0[4224 + 5 * mv.toNat + (ti - 1#32).toNat]?.getD 0#32 := by
      have h1 := hikt.2.2.1 (4224 + 5 * mv.toNat + (ti - 1#32).toNat) (by omega) (Or.inl (by omega))
      rw [← h1, List.getElem?_eq_getElem (by omega), Option.getD_some]
    generalize hv_def : scrt[4224 + 5 * mv.toNat + (ti - 1#32).toNat]'(by omega) >>> 1 = v
    have hv_n : v.toNat = (scr0[4224 + 5 * mv.toNat + (ti - 1#32).toNat]?.getD 0#32).toNat / 2 := by
      rw [← hv_def, scr_bv32_lshr1_nat, htl_eq]
    refine scr_jnz_uge (fun hv_ge => hstep_t scrt mt ⟨hikt, fun hinv0 hinc => ?_, hmt⟩)
      (fun hv_lt => ?_)
    · obtain ⟨hti_te, htr_s⟩ := hsemt hinv0 hinc
      refine ⟨by omega, fun β hβ => ?_⟩
      obtain ⟨j, hj, hlv0, hmk, hev⟩ := htr_s β hβ
      by_cases hjeq : j = (ti - 1#32).toNat
      · subst hjeq
        exfalso
        have htl_lt := (hinv0.2.2.2.2.1.2.2.2.2.2.1 (ti - 1#32).toNat (by omega)).1
        rw [hmv_n, hnv_n] at htl_lt; change nv.toNat ≤ v.toNat at hv_ge; omega
      · exact ⟨j, by omega, hlv0, hmk, hev⟩
    refine scr_off_load_wp (scr_off_k_add 6 (by omega)) (by omega) hmt ?_
    refine scr_jnz_and_eq0 (fun hfl0 => hstep_t scrt mt ⟨hikt, fun hinv0 hinc => ?_, hmt⟩)
      (fun hfl_nz => ?_)
    · obtain ⟨hti_te, htr_s⟩ := hsemt hinv0 hinc
      refine ⟨by omega, fun β hβ => ?_⟩
      obtain ⟨j, hj, hlv0, hmk, hev⟩ := htr_s β hβ
      by_cases hjeq : j = (ti - 1#32).toNat
      · subst hjeq; exfalso; rw [hmv_n, ← hv_n, List.getElem?_eq_getElem (by omega),
          Option.getD_some] at hmk; exact hmk hfl0
      · exact ⟨j, by omega, hlv0, hmk, hev⟩
    refine scr_off_andnot_store_wp (scr_off_k_add 6 (by omega)) (by omega) hmt fun m1 hm1 => ?_
    generalize hscr1 : scrt.set (4224 + 6 * mv.toNat + v.toNat)
      (scrt[4224 + 6 * mv.toNat + v.toNat]'(by omega) &&& ~~~2) = scr1 at hm1
    have hik1 := core_inv_flags hmv_n hikt (Nat.lt_of_lt_of_le hv_lt hnv_le) rfl hscr1.symm
    have hl1 : scr1.length = scr0.length := hik1.2.1
    refine scr_off_load_wp (scr_off1_add hmv_hi (by omega)) (by omega) hm1 ?_
    have hrsn_eq : scr1[4224 + mv.toNat + v.toNat]'(by omega) =
        scr0[4224 + mv.toNat + v.toNat]?.getD 0xFFFFFFFF#32 := by
      have h1 := hik1.2.2.1 (4224 + mv.toNat + v.toNat) (by omega) (Or.inl (by omega))
      rw [List.getElem?_eq_getElem (by omega : 4224 + mv.toNat + v.toNat < scr0.length),
        Option.getD_some]
      exact Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), h1,
        List.getElem?_eq_getElem (by omega)])
    generalize hrsn_def : scr1[4224 + mv.toNat + v.toNat]'(by omega) = rsn
    refine scr_jnz_uge (fun hrsn_ge => hstep_t scr1 m1 ⟨hik1, fun hinv0 hinc => ?_, hm1⟩)
      (fun hrsn_lt => ?_)
    · obtain ⟨hti_te, htr_s⟩ := hsemt hinv0 hinc
      have hcore_1 : ∀ c < nc.toNat, dk6IsCore scr1 c ↔ dk6IsCore scrt c := fun c _ => by
        have hmv1 : (scr1[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
          rw [hik1.2.2.1 fkhMaxV (by unfold fkhMaxV; omega) (Or.inl (by unfold fkhMaxV; omega)),
            hmv_n]
        have hmvt : (scrt[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
          rw [hikt.2.2.1 fkhMaxV (by unfold fkhMaxV; omega) (Or.inl (by unfold fkhMaxV; omega)),
            hmv_n]
        dsimp only [dk6IsCore, dk6Meta]; rw [hmv1, hmvt, ← hscr1, List.getElem?_set_ne (by omega)]
      refine ⟨by omega, fun β hβ => ?_⟩
      obtain ⟨j, hj, hlv0, hmk, hev⟩ := htr_s β (fun c hc hcr =>
        hβ c hc ((hcore_1 c (by rw [hnc_n] at hc; exact hc)).mpr hcr))
      by_cases hjeq : j = (ti - 1#32).toNat
      · subst hjeq; exfalso
        have hrsn_p := hinv0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 (ti - 1#32).toNat (by omega)
        dsimp only at hrsn_p; rw [hmv_n, ← hv_n, ← hrsn_eq, hrsn_def, hnc_n] at hrsn_p
        rcases hrsn_p with ⟨_, hpos⟩ | ⟨hlt_r, _⟩
        · rw [hmv_n, ← hv_n] at hlv0; rw [hlv0] at hpos; exact Nat.lt_irrefl 0 hpos
        · change nc.toNat ≤ rsn.toNat at hrsn_ge; omega
      · have hnd := (hinv0.2.2.2.2.1.2.2.2.2.2.2.1 j (ti - 1#32).toNat (by omega) (by omega)).1
        rw [hmv_n] at hnd hmk hlv0 hev ⊢
        refine ⟨j, by omega, hlv0, ?_, hev⟩
        rw [← hscr1, List.getElem?_set_ne (by omega)]; exact hmk
    refine scr_off_or_store_wp (scr_off_k_add 33 (by omega)) (by omega) hm1 fun m2 hm2 => ?_
    generalize hscr2 : scr1.set (4224 + 33 * mv.toNat + rsn.toNat)
      (scr1[4224 + 33 * mv.toNat + rsn.toNat]'(by omega) ||| 2147483648) = scr2 at hm2
    have hik2 := core_inv_meta_or hmv_n hnc_le hik1 hrsn_lt rfl (by omega) hscr2.symm
    have hl2 : scr2.length = scr0.length := hik2.2.1
    refine scr_off_load_wp (scr_off_k_add 29 (by omega)) (by omega) hm2 ?_
    refine scr_off_load_wp (scr_off_k_add 33 (by omega)) (by omega) hm2 ?_
    refine head_wp_and rfl rfl ?_
    refine wp_join0 (fun mj => ∃ scrj, TraceMem (ti - 1#32) scrj mj)
      (fun _ mj ⟨scrj, hikj, hsemj, hmj⟩ => by
        rw [Blocks.get_here]; exact hstep_t scrj mj ⟨hikj, hsemj, hmj⟩)
      (fun _ hJc => ?_)
    refine head_wp_add rfl rfl ?_
    have hcl := fidCoreInv_clause_ok hmv_n hnc_n hik2 hrsn_lt
    rw [hac_n, ← scr_getElem_getD (by omega), ← scr_getElem_getD (by omega)] at hcl
    refine scr_jnz_ule (fun _ => ?_) (fun hgt => head_wp_jump rfl rfl (hJc m2 ⟨scr2, hik2,
      fun _ _ => by
        exfalso
        have h1 := hcl.1
        have hadd : (scr2[4224 + 29 * mv.toNat + rsn.toNat]'(by omega) +
            (scr2[4224 + 33 * mv.toNat + rsn.toNat]'(by omega) &&& 65535#32)).toNat =
            (scr2[4224 + 29 * mv.toNat + rsn.toNat]'(by omega)).toNat +
            (scr2[4224 + 33 * mv.toNat + rsn.toNat]'(by omega) &&& 65535#32).toNat :=
          scr_bv32_add (by omega)
        change acap.toNat < (scr2[4224 + 29 * mv.toNat + rsn.toNat]'(by omega) +
          (scr2[4224 + 33 * mv.toNat + rsn.toNat]'(by omega) &&& 65535#32)).toNat at hgt
        omega, hm2⟩))
    refine core_trace_mark_wp hmv_n hmv_lo hmv_hi hnv_le hfit hlt_cap (scr_bv32_and_ffff_le _)
      hcl.1 hik2 hm2 (fun scr' m' hik' hcore' hmono' hmk' hm' =>
        hJc m' ⟨scr', hik', fun hinv0 hinc => ?_, hm'⟩)
    obtain ⟨hti_te, htr_s⟩ := hsemt hinv0 hinc
    refine ⟨by omega, fun β hβ => ?_⟩
    have hcore_t2 : ∀ c < nc.toNat, dk6IsCore scrt c → dk6IsCore scr2 c := fun c hc hcr => by
      have hmvt : (scrt[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
        rw [hikt.2.2.1 fkhMaxV (by unfold fkhMaxV; omega) (Or.inl (by unfold fkhMaxV; omega)),
          hmv_n]
      have hmv2 : (scr2[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
        rw [hik2.2.2.1 fkhMaxV (by unfold fkhMaxV; omega) (Or.inl (by unfold fkhMaxV; omega)),
          hmv_n]
      dsimp only [dk6IsCore, dk6Meta] at hcr ⊢; rw [hmv2]
      by_cases hcr_eq : c = rsn.toNat
      · subst hcr_eq; rw [← hscr2, List.getElem?_set_self (by omega), Option.getD_some]
        exact bv32_or_core_ne0 _
      · rw [← hscr2, List.getElem?_set_ne (by omega), ← hscr1,
          List.getElem?_set_ne (by omega), ← hmvt]
        exact hcr
    have hrsn_core : dk6IsCore scr' rsn.toNat := by
      refine (hcore' rsn.toNat hrsn_lt).mpr ?_
      have hmv2 : (scr2[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
        rw [hik2.2.2.1 fkhMaxV (by unfold fkhMaxV; omega) (Or.inl (by unfold fkhMaxV; omega)),
          hmv_n]
      dsimp only [dk6IsCore, dk6Meta]
      rw [hmv2, ← hscr2, List.getElem?_set_self (by omega), Option.getD_some]
      exact bv32_or_core_ne0 _
    obtain ⟨j, hj, hlv0, hmk, hev⟩ := htr_s β (fun c hc hcr => hβ c hc
      ((hcore' c (by rw [hnc_n] at hc; exact hc)).mpr
        (hcore_t2 c (by rw [hnc_n] at hc; exact hc) hcr)))
    by_cases hjeq : j = (ti - 1#32).toNat
    · subst hjeq
      have hsat_r : dk6Sat β scr0 rsn.toNat := hβ rsn.toNat (by rw [hnc_n]; exact hrsn_lt) hrsn_core
      have hfp :
          evalLitVal β (scr0[4224 + 5 * mv.toNat + (ti - 1#32).toNat]?.getD 0#32).toNat =
          false := by
        rw [hmv_n] at hev
        dsimp only [evalLitVal, litVar, litSign] at hev ⊢
        let x := (scr0[4224 + 5 * mv.toNat + (ti - 1#32).toNat]?.getD 0#32).toNat
        have hdiv_x : (x ^^^ 1) / 2 = x / 2 := by rw [fa1_nat_xor1_eq]; omega
        have hmod_x : (x ^^^ 1) % 2 = 1 - x % 2 := by rw [fa1_nat_xor1_eq]; omega
        rw [hdiv_x, hmod_x] at hev
        by_cases hpm : x % 2 = 0
        · rw [hpm] at hev ⊢; cases hβv : β (x / 2) <;> simp [hβv] at hev ⊢
        · have h1 : x % 2 = 1 := by omega
          rw [h1] at hev ⊢; cases hβv : β (x / 2) <;> simp [hβv] at hev ⊢
      have hrsn_p := hinv0.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 (ti - 1#32).toNat (by omega)
      dsimp only at hrsn_p; rw [hmv_n, ← hv_n, ← hrsn_eq, hrsn_def, hnc_n] at hrsn_p
      have hrsn_ok : ∀ k < dk6Sz scr0 rsn.toNat,
          dk6Lit scr0 rsn.toNat k ≠
            (scr0[4224 + 5 * mv.toNat + (ti - 1#32).toNat]?.getD 0#32).toNat →
          ∃ j' < (ti - 1#32).toNat,
            (scr0[4224 + 5 * mv.toNat + j']?.getD 0#32).toNat = dk6Lit scr0 rsn.toNat k ^^^ 1 := by
        rcases hrsn_p with ⟨_, hpos⟩ | ⟨_, _, hall⟩
        · rw [hmv_n, ← hv_n] at hlv0; rw [hlv0] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
        · exact hall
      obtain ⟨k, hk, hev_k⟩ := hsat_r
      have hne_tl :
          dk6Lit scr0 rsn.toNat k ≠
            (scr0[4224 + 5 * mv.toNat + (ti - 1#32).toNat]?.getD 0#32).toNat :=
        fun heq => by rw [heq, hfp] at hev_k; exact Bool.false_ne_true hev_k
      obtain ⟨j', hj'_lt, htj'⟩ := hrsn_ok k hk hne_tl
      have hnd := (hinv0.2.2.2.2.1.2.2.2.2.2.2.1 j' (ti - 1#32).toNat hj'_lt (by omega))
      rw [hmv_n] at hnd
      have hdiv_k : (dk6Lit scr0 rsn.toNat k ^^^ 1) / 2 = dk6Lit scr0 rsn.toNat k / 2 := by
        rw [fa1_nat_xor1_eq]; omega
      have hlv_j0 :
          scr0[4224 + (scr0[4224 + 5 * mv.toNat + j']?.getD 0#32).toNat / 2]?.getD 0#32 =
          0#32 := by
        have hle := hnd.2; rw [hmv_n] at hlv0; rw [hlv0] at hle
        exact BitVec.eq_of_toNat_eq (by have : (0#32 : BitVec 32).toNat = 0 := rfl; omega)
      have hsz_eq2 : (scr2[4224 + 33 * mv.toNat + rsn.toNat]'(by omega) &&& 65535#32).toNat =
          dk6Sz scr0 rsn.toNat := by
        dsimp only [dk6Sz, dk6Meta]; rw [hmv_n, ← (hik2.2.2.2 rsn.toNat hrsn_lt).1,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hoff_eq2 :
          (scr2[4224 + 29 * mv.toNat + rsn.toNat]'(by omega)).toNat = dk6Off scr0 rsn.toNat := by
        dsimp only [dk6Off]
        rw [hmv_n, ← hik2.2.2.1 (4224 + 29 * mv.toNat + rsn.toNat) (by omega)
          (Or.inr (Or.inl ⟨by omega, by omega⟩)),
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hlit_lt := (hinv0.2.1.2.2.1 rsn.toNat (by rw [hnc_n]; exact hrsn_lt)).2.1 k hk
      rw [hnv_n] at hlit_lt
      have hmk_k := hmk' k (by
        change k < (scr2[4224 + 33 * mv.toNat + rsn.toNat]'(by omega) &&& 65535#32).toNat
        rw [hsz_eq2]; exact hk)
      dsimp only at hmk_k
      have hlk_eq :
          (scr0[4224 + 47 * mv.toNat +
            (scr2[4224 + 29 * mv.toNat + rsn.toNat]'(by omega)).toNat + k]?.getD 0#32).toNat =
          dk6Lit scr0 rsn.toNat k := by dsimp only [dk6Lit]; rw [hmv_n, hoff_eq2]
      rw [hlk_eq] at hmk_k
      have hne_v : dk6Lit scr0 rsn.toNat k / 2 ≠ v.toNat := by
        rw [hv_n, ← hdiv_k, ← htj']; exact hnd.1
      refine ⟨j', hj'_lt, ?_, ?_, ?_⟩
      · rw [hmv_n]; exact hlv_j0
      · rw [hmv_n, htj', hdiv_k]; exact hmk_k (by omega) hne_v
      · rw [hmv_n, htj', fa1_nat_xor1_inv]; exact hev_k
    · have hnd := (hinv0.2.2.2.2.1.2.2.2.2.2.2.1 j (ti - 1#32).toNat (by omega) (by omega)).1
      have htl_lt := (hinv0.2.2.2.2.1.2.2.2.2.2.1 j (by omega)).1
      rw [hmv_n] at hnd htl_lt hlv0 hmk hev ⊢
      refine ⟨j, by omega, hlv0, ?_, hev⟩
      refine hmono' _ (by rw [hnv_n] at htl_lt; omega) ?_
      rw [← hscr2, List.getElem?_set_ne (by omega), ← hscr1, List.getElem?_set_ne (by omega)]
      exact hmk
  · change ti.toNat ≤ 0 at hti_zero
    have hti0' : ti.toNat = 0 := by omega
    refine wp_while_state1 (α := BitVec 32 × List (BitVec 32))
      (fun st => st.1) (fun st => nv.toNat - st.1.toNat)
      (fun st mf => st.1.toNat ≤ nv.toNat ∧ FidCoreInv scr0 mv.toNat nc.toNat st.2 ∧
        (∀ c < nc.toNat, dk6IsCore st.2 c ↔ dk6IsCore scrt c) ∧
        (∀ u < st.1.toNat, (st.2[4224 + 6 * mv.toNat + u]?.getD 0#32 &&& 2#32) = 0#32) ∧
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2 ⋆ R) mf)
      (fun _ hLf => head_wp_jump rfl rfl (hLf (0#32, scrt) mt ⟨Nat.zero_le _, hikt,
        fun _ _ => Iff.rfl, fun _ h => absurd h (Nat.not_lt_zero _), hmt⟩)) ?_
    rintro _ ⟨f, scrf⟩ mf ⟨hf_le, hikf, hcore_f, hcl_f, hmf⟩ hLf
    dsimp only at hf_le hikf hcore_f hcl_f hmf hLf
    rw [Blocks.get_here]; dsimp only
    have hlf : scrf.length = scr0.length := hikf.2.1
    refine scr_jnz_ult (fun hf_lt => ?_) (fun hf_ge => head_wp_jump rfl rfl
      (hJ2 f scrf mf hikf (fun u hu => by
        have hmv_f : (scrf[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
          rw [hikf.2.2.1 fkhMaxV (by unfold fkhMaxV; omega) (Or.inl (by unfold fkhMaxV; omega)),
            hmv_n]
        have hnv_f : (scrf[fkhNv]?.getD 0#32).toNat = nv.toNat := by
          rw [hikf.2.2.1 fkhNv (by unfold fkhNv; omega) (Or.inl (by unfold fkhNv; omega)), hnv_n]
        rw [hmv_f]; rw [hnv_f] at hu; exact hcl_f u (by omega))
        (fun hinv0 hinc β hβ => by
          obtain ⟨_, htr0⟩ := hsemt hinv0 hinc
          rw [hti0'] at htr0
          obtain ⟨j, hj, _⟩ := htr0 β (fun c hc hcr => hβ c (by rw [hnc_n] at hc; exact hc)
            ((hcore_f c (by rw [hnc_n] at hc; exact hc)).mpr hcr))
          exact absurd hj (Nat.not_lt_zero _)) hmf))
    have hf1 : (f + 1#32).toNat = f.toNat + 1 := scr_bv32_add1 (by omega)
    refine scr_off_andnot_store_wp (scr_off_k_add 6 (by omega)) (by omega) hmf fun m' hm' => ?_
    refine head_wp_add rfl rfl ?_
    refine head_wp_jump rfl rfl (hLf (f + 1#32, _) m' (by dsimp only; rw [hf1]; omega)
      ⟨by dsimp only; rw [hf1]; omega, fidCoreInv_set_flags hmv_n hikf (by omega) _, ?_, ?_, hm'⟩)
    · intro c hc
      have hmv_f : (scrf[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
        rw [hikf.2.2.1 fkhMaxV (by unfold fkhMaxV; omega) (Or.inl (by unfold fkhMaxV; omega)),
          hmv_n]
      have hmv_s : ∀ val,
          ((scrf.set (4224 + 6 * mv.toNat + f.toNat) val)[fkhMaxV]?.getD 0#32).toNat =
          mv.toNat := fun _ => by rw [List.getElem?_set_ne (by unfold fkhMaxV; omega), hmv_f]
      dsimp only [dk6IsCore, dk6Meta] at hcore_f ⊢
      rw [hmv_s, List.getElem?_set_ne (by omega), ← hmv_f]; exact hcore_f c hc
    · intro u hu
      rw [hf1] at hu
      by_cases huf : u < f.toNat
      · rw [List.getElem?_set_ne (by omega)]; exact hcl_f u huf
      · have hueq : u = f.toNat := by omega
        subst hueq; rw [List.getElem?_set_self (by omega), Option.getD_some]
        exact bv32_clear_bit1_eq0 _

/-! ## 4. Phase 3 Active-Clause Closure Sub-WP (`D7e` Simplified) -/

/-- Extracted C0 `Expr` for one active clause's learned-antecedent closure in Phase 3 (`D7e`). -/
@[expose] public noncomputable def corePhase3ClauseExpr (pScr : BitVec 64)
    (mv nc acap cid' cmeta off sz : BitVec 32) (chg_c : Bool)
    (Jc : Cont [.bool]) : Expr Val Cont [] :=
  let o_cl_meta : BitVec 32 := 4224 + 33 * mv
  let o_cl_aux : BitVec 32 := 4224 + 37 * mv
  let o_arena : BitVec 32 := 4224 + 47 * mv
  Expr.group (sig := [[.bool]]) (fun _ =>
    Blocks.cons (fun p_36 => Expr.jump Jc (Arg.var p_36.fst, ())) Blocks.nil) fun Jm =>
  Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
              args := (Arg.var cmeta, Arg.imm 1073741824, ()) } fun p =>
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool (by decide),
              args := (Arg.var p.fst, Arg.imm 0, ()) } fun p =>
  Expr.jnz (Arg.var p.fst)
    (fa2ScrOffPtr pScr o_cl_aux cid' fun p_a =>
     Expr.load i32 (Arg.var p_a) fun ld_8 =>
     Expr.group (sig := [[.bool]]) (fun _ =>
       Blocks.cons (fun p => Expr.jump Jm.fst (Arg.var p.fst, ())) Blocks.nil) fun Jw =>
     Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                 args := (Arg.var off, Arg.var sz, ()) } fun p =>
     Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                 args := (Arg.var p.fst, Arg.var ld_8, ()) } fun p =>
     Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ule i32 Ty.bool (by decide),
                 args := (Arg.var p.fst, Arg.var acap, ()) } fun p =>
     Expr.jnz (Arg.var p.fst)
       (Expr.group (sig := [[.bool, i32]]) (fun Js_2 =>
          Blocks.cons (fun p_loop =>
            Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                        args := (Arg.var p_loop.snd.fst, Arg.var ld_8, ()) } fun p_36 =>
            Expr.jnz (Arg.var p_36.fst)
              (Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                           args := (Arg.var o_arena, Arg.var off, ()) } fun p_37 =>
               Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                           args := (Arg.var p_37.fst, Arg.var sz, ()) } fun p_38 =>
               fa2ScrOffPtr pScr p_38.fst p_loop.snd.fst fun p_42 =>
               Expr.load i32 (Arg.var p_42) fun ld_9 =>
               Expr.group (sig := [[.bool]]) (fun _ =>
                 Blocks.cons (fun p_43 =>
                   Expr.let_ { sig := [i32, i32], code := OpCode.add i32,
                               args := (Arg.var p_loop.snd.fst, Arg.imm 1, ()) } fun p =>
                   Expr.jump Js_2.fst (Arg.var p_43.fst, Arg.var p.fst, ())) Blocks.nil) fun Js_k =>
               Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool (by decide),
                           args := (Arg.var ld_9, Arg.var nc, ()) } fun p_43 =>
               Expr.jnz (Arg.var p_43.fst)
                 (fa2ScrOffPtr pScr o_cl_meta ld_9 fun p_47 =>
                  Expr.load i32 (Arg.var p_47) fun ld_10 =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                              args := (Arg.var ld_10, Arg.imm 2147483648, ()) } fun p_48 =>
                  Expr.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool
                                (by decide),
                              args := (Arg.var p_48.fst, Arg.imm 0, ()) } fun p_49 =>
                  Expr.jnz (Arg.var p_49.fst)
                    (fa2ScrOffPtr pScr o_cl_meta ld_9 fun pa3 =>
                     fa2ScrOffPtr pScr o_cl_meta ld_9 fun p_53 =>
                     Expr.load i32 (Arg.var p_53) fun ld =>
                     Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                                 args := (Arg.var ld, Arg.imm 2147483648, ()) } fun p_54 =>
                     Expr.store (Arg.var p_54.fst) (Arg.var pa3)
                       (Expr.jump Js_k.fst (Arg.imm true, ())))
                    (Expr.jump Js_k.fst (Arg.var p_loop.fst, ())))
                 (Expr.jump Js_k.fst (Arg.var p_loop.fst, ())))
              (Expr.jump Jw.fst (Arg.var p_loop.fst, ()))) Blocks.nil) fun Js =>
        Expr.jump Js.fst (Arg.var chg_c, Arg.imm 0, ()))
       (Expr.jump Jw.fst (Arg.var chg_c, ())))
    (Expr.jump Jm.fst (Arg.var chg_c, ()))

/-- FrameCalc WP proof for one active clause in Phase 3 (`corePhase3ClauseExpr`). -/
public theorem core_phase3_clause_wp {Γ : Env} {Q : Post []} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {R : Mem 64 → Prop}
    {scr0 scrc : List (BitVec 32)} {mv nc acap cid' cmeta off sz : BitVec 32}
    {chg_c : Bool} {Jc : Cont [.bool]} {mc : Mem 64}
    (hmv_n : (scr0[fkhMaxV]?.getD 0#32).toNat = mv.toNat)
    (hnc_n : (scr0[fkhNc]?.getD 0#32).toNat = nc.toNat)
    (hmv_lo : 256 ≤ mv.toNat) (hmv_hi : mv.toNat ≤ 8192)
    (hnc_le : nc.toNat ≤ 4 * mv.toNat) (hnv_le : (scr0[fkhNv]?.getD 0#32).toNat ≤ mv.toNat)
    (hfit : 4224 + 47 * mv.toNat + acap.toNat ≤ scr0.length)
    (hlt_cap : scr0.length < 2 ^ 30)
    (hcid'_lt : cid'.toNat < nc.toNat)
    (hsz_le : sz.toNat ≤ 65535)
    (_hos_le : off.toNat + sz.toNat ≤ acap.toNat)
    (hoff_eq : off.toNat = dk6Off scr0 cid'.toNat)
    (hsz_eq : sz.toNat = dk6Sz scr0 cid'.toNat)
    (hcmeta_lrn : (cmeta &&& 0x40000000#32) ≠ 0#32 ↔ dk6IsLrn scr0 cid'.toNat)
    (hlrn_le : (cmeta &&& 0x40000000#32) ≠ 0#32 →
      off.toNat + sz.toNat + (scrc[4224 + 37 * mv.toNat + cid'.toNat]?.getD 0#32).toNat ≤
        acap.toNat)
    (hikc : FidCoreInv scr0 mv.toNat nc.toNat scrc)
    (hclean_c : DefK6Inv scr0 → DefK6FlagsClean scrc)
    (hsemc : DefK6Inv scr0 → scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      CorePhase3Sem scr0 scrc (cid'.toNat + 1))
    (hmc : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scrc ⋆ R) mc)
    (hJc : ∀ (ch : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
      FidCoreInv scr0 mv.toNat nc.toNat scr' →
      (DefK6Inv scr0 → DefK6FlagsClean scr') →
      (DefK6Inv scr0 → scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
        CorePhase3Sem scr0 scr' cid'.toNat) →
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Jc (ch, ()) m') :
    wp Γ Q X (corePhase3ClauseExpr h.scratch_buf mv nc acap cid' cmeta off sz chg_c Jc) mc := by
  let PostMem : Bool × List (BitVec 32) → Mem 64 → Prop := fun st m =>
    FidCoreInv scr0 mv.toNat nc.toNat st.2 ∧ (DefK6Inv scr0 → DefK6FlagsClean st.2) ∧
    (DefK6Inv scr0 → scr0[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      CorePhase3Sem scr0 st.2 cid'.toNat) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf st.2 ⋆ R) m
  have hlc : scrc.length = scr0.length := hikc.2.1
  dsimp only [corePhase3ClauseExpr, fa2ScrOffPtr, fa2ScrPtr]
  refine wp_join_state1 (α := Bool × List (BitVec 32)) (fun st => st.1) PostMem
    (fun _ ⟨ch, scr'⟩ m' ⟨hik', hcl', hsem', hm'⟩ => by
      dsimp only at hik' hcl' hsem' hm'; rw [Blocks.get_here]
      exact head_wp_jump rfl rfl (hJc ch scr' m' hik' hcl' hsem' hm'))
    (fun _ hJm => ?_)
  refine scr_jnz_and_ne0 (fun hlrn => ?_) (fun hnot_lrn => head_wp_jump rfl rfl
    (hJm (chg_c, scrc) mc ⟨hikc, hclean_c, fun hinv0 hinc => by
      have ⟨hunsat, hcls⟩ := hsemc hinv0 hinc
      refine ⟨hunsat, fun c hc1 hc2 hcore hclrn => ?_⟩
      by_cases hceq : c = cid'.toNat
      · subst hceq; exact absurd hnot_lrn (hcmeta_lrn.mpr hclrn)
      · exact hcls c (by omega) hc2 hcore hclrn, hmc⟩))
  have hi37 := scr_reg_lt_ac 37 4 (Nat.lt_of_lt_of_le hcid'_lt hnc_le) (hlc ▸ hfit)
  refine scr_off_load_wp (scr_off_k_add_lt 37 hi37 (hlc ▸ hlt_cap)) hi37 hmc ?_
  have hosn_le : off.toNat + sz.toNat +
      (scrc[4224 + 37 * mv.toNat + cid'.toNat]'hi37).toNat ≤ acap.toNat := by
    have h1 := hlrn_le hlrn; rwa [← scr_getElem_getD hi37] at h1
  let n_ant := scrc[4224 + 37 * mv.toNat + cid'.toNat]'hi37
  have hnant_eq : n_ant.toNat = dk6Aux scr0 cid'.toNat := by
    dsimp only [n_ant, dk6Aux]
    have h1 := hikc.2.2.1 (4224 + 37 * mv.toNat + cid'.toNat) (by omega)
      (Or.inr (Or.inr (by omega)))
    rw [hmv_n, ← h1, List.getElem?_eq_getElem hi37, Option.getD_some]
  refine wp_join_state1 (α := Bool × List (BitVec 32)) (fun st => st.1) PostMem
    (fun _ ⟨ch, scr'⟩ m' hst => by
      rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hJm (ch, scr') m' hst))
    (fun _ hJw => ?_)
  refine head_wp_add rfl rfl <| head_wp_add rfl rfl ?_
  refine scr_jnz_ule (fun _ => ?_) (fun hgt => head_wp_jump rfl rfl (hJw (chg_c, scrc) mc
    ⟨hikc, hclean_c, fun _ _ => by
      exfalso
      have hna_le : off.toNat + sz.toNat + n_ant.toNat ≤ acap.toNat := hosn_le
      have hadd : ((off + sz) + n_ant).toNat = off.toNat + sz.toNat + n_ant.toNat := by
        rw [scr_bv32_add (by rw [scr_bv32_add (by omega)]; omega), scr_bv32_add (by omega)]
      change acap.toNat < ((off + sz) + n_ant).toNat at hgt; omega, hmc⟩))
  let AntInv (j : BitVec 32) (scr : List (BitVec 32)) (m : Mem 64) : Prop :=
    FidCoreInv scr0 mv.toNat nc.toNat scr ∧ (DefK6Inv scr0 → DefK6FlagsClean scr) ∧
    (∀ c < nc.toNat, dk6IsCore scrc c → dk6IsCore scr c) ∧
    (DefK6Inv scr0 → ∀ c, cid'.toNat + 1 ≤ c → c < nc.toNat → dk6IsCore scr c → dk6IsCore scrc c) ∧
    (∀ k < j.toNat, dk6Ant scr0 cid'.toNat k < nc.toNat →
      dk6IsCore scr (dk6Ant scr0 cid'.toNat k)) ∧
    (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m
  refine wp_while_state (ts := [.bool, i32]) (α := Bool × BitVec 32 × List (BitVec 32))
    (fun st => (st.1, st.2.1, ())) (fun st => n_ant.toNat - st.2.1.toNat)
    (fun st mj => st.2.1.toNat ≤ n_ant.toNat ∧ AntInv st.2.1 st.2.2 mj)
    (fun _ hLj => head_wp_jump rfl rfl (hLj (chg_c, 0#32, scrc) mc ⟨Nat.zero_le _, hikc, hclean_c,
      fun _ _ h => h, fun _ _ _ _ h => h, fun _ h => absurd h (Nat.not_lt_zero _), hmc⟩)) ?_
  rintro _ ⟨chgj, j, scrj⟩ mj ⟨hj_le, hikj, hclj, hmono, hhi_eq, hant_j, hmj⟩ hLj
  dsimp only at hj_le hikj hclj hmono hhi_eq hant_j hmj hLj
  rw [Blocks.get_here]; dsimp only
  have hlj : scrj.length = scr0.length := hikj.2.1
  refine scr_jnz_ult (fun hj_lt => ?_) (fun hj_ge => head_wp_jump rfl rfl (hJw (chgj, scrj) mj
    ⟨hikj, hclj, fun hinv0 hinc => by
      have ⟨hunsat, hcls⟩ := hsemc hinv0 hinc
      refine ⟨fun β hβ => hunsat β (fun c hc hcr =>
          hβ c hc (hmono c (by rw [hnc_n] at hc; exact hc) hcr)),
        fun c hc1 hc2 hcore hclrn k hk => ?_⟩
      by_cases hceq : c = cid'.toNat
      · subst hceq
        have ha_lt :=
          (hinv0.2.1.2.2.1 cid'.toNat (by rw [hnc_n]; exact hcid'_lt)).2.2.2 hclrn |>.1 k hk
        change n_ant.toNat ≤ j.toNat at hj_ge
        rw [← hnant_eq] at hk
        exact hant_j k (by omega) (by omega)
      · have hcr_c := hhi_eq hinv0 c (by omega) (by rw [hnc_n] at hc2; exact hc2) hcore
        have hka := hcls c (by omega) hc2 hcr_c hclrn k hk
        have ha_lt := (hinv0.2.1.2.2.1 c hc2).2.2.2 hclrn |>.1 k hk
        exact hmono _ (by rw [hnc_n] at hc2; omega) hka, hmj⟩))
  have hj1 : (j + 1#32).toNat = j.toNat + 1 := scr_bv32_add1 (by omega)
  refine scr_add3_load_wp (scr_off_k_add3 47 (by omega)) (by omega) hmj ?_
  let ant := scrj[4224 + 47 * mv.toNat + off.toNat + sz.toNat + j.toNat]'(by omega)
  have hant_eq : ant.toNat = dk6Ant scr0 cid'.toNat j.toNat := by
    dsimp only [ant, dk6Ant]
    have h1 := hikj.2.2.1 (4224 + 47 * mv.toNat + off.toNat + sz.toNat + j.toNat) (by omega)
      (Or.inr (Or.inr (by omega)))
    rw [hmv_n, ← hoff_eq, ← hsz_eq, ← h1, List.getElem?_eq_getElem (by omega), Option.getD_some]
  refine wp_join_state1 (α := Bool × List (BitVec 32)) (fun st => st.1)
    (fun st mk => AntInv (j + 1#32) st.2 mk)
    (fun _ ⟨chgk, scrk⟩ mk hinv_k => by
      dsimp only at hinv_k; rw [Blocks.get_here]; dsimp only
      refine head_wp_add rfl rfl ?_
      exact head_wp_jump rfl rfl (hLj (chgk, j + 1#32, scrk) mk
        (by dsimp only [n_ant]; rw [hj1]; omega)
        ⟨by dsimp only [n_ant]; rw [hj1]; omega, hinv_k⟩))
    (fun _ hJk => ?_)
  refine scr_jnz_ult (fun hant_lt => ?_) (fun hant_ge => head_wp_jump rfl rfl (hJk (chgj, scrj) mj
    ⟨hikj, hclj, hmono, hhi_eq, fun k hk hlt => by
      rw [hj1] at hk
      by_cases hkj : k < j.toNat
      · exact hant_j k hkj hlt
      · have hkeq : k = j.toNat := by omega
        subst hkeq; rw [← hant_eq] at hlt; change nc.toNat ≤ ant.toNat at hant_ge; omega, hmj⟩))
  have hi33 := scr_reg_lt_ac 33 4 (Nat.lt_of_lt_of_le hant_lt hnc_le) (hlj ▸ hfit)
  have hltj : scrj.length < 2 ^ 30 := hlj ▸ hlt_cap
  refine scr_off_load_wp (scr_off_k_add_lt 33 hi33 hltj) hi33 hmj ?_
  refine scr_jnz_and_eq0 (fun _ => ?_) (fun halready => head_wp_jump rfl rfl (hJk (chgj, scrj) mj
    ⟨hikj, hclj, hmono, hhi_eq, fun k hk hlt => by
      rw [hj1] at hk
      by_cases hkj : k < j.toNat
      · exact hant_j k hkj hlt
      · have hkeq : k = j.toNat := by omega
        subst hkeq; rw [← hant_eq]
        have hmv_j : (scrj[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
          rw [hikj.2.2.1 fkhMaxV (by unfold fkhMaxV; omega) (Or.inl (by unfold fkhMaxV; omega)),
            hmv_n]
        dsimp only [dk6IsCore, dk6Meta]; rw [hmv_j, List.getElem?_eq_getElem hi33, Option.getD_some]
        exact halready, hmj⟩))
  refine scr_off_or_store_wp (scr_off_k_add_lt 33 hi33 hltj) hi33 hmj fun m' hm' =>
    head_wp_jump rfl rfl (hJk (true, _) m'
      ⟨core_inv_meta_or hmv_n hnc_le hikj hant_lt rfl (by omega) rfl, ?_, ?_, ?_, ?_, hm'⟩)
  · intro hinv0
    have hmv_j : (scrj[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
      rw [hikj.2.2.1 fkhMaxV (by unfold fkhMaxV; omega) (Or.inl (by unfold fkhMaxV; omega)), hmv_n]
    refine dk6_flagsClean_congr (List.getElem?_set_ne (by unfold fkhMaxV; omega))
      (List.getElem?_set_ne (by unfold fkhNv; omega)) (fun v hv => ?_) (hclj hinv0)
    have hnv_j : (scrj[fkhNv]?.getD 0#32).toNat ≤ mv.toNat := by
      rw [hikj.2.2.1 fkhNv (by unfold fkhNv; omega) (Or.inl (by unfold fkhNv; omega))]; exact hnv_le
    rw [List.getElem?_set_ne (by rw [hmv_j]; omega)]
  · intro c hc hcr
    have hmv_j : (scrj[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
      rw [hikj.2.2.1 fkhMaxV (by unfold fkhMaxV; omega) (Or.inl (by unfold fkhMaxV; omega)), hmv_n]
    have hmv_s : ((scrj.set (4224 + 33 * mv.toNat + ant.toNat)
        (scrj[4224 + 33 * mv.toNat + ant.toNat]'hi33 ||| 2147483648#32))[fkhMaxV]?.getD
        0#32).toNat = mv.toNat := by
      rw [List.getElem?_set_ne (by unfold fkhMaxV; omega), hmv_j]
    dsimp only [dk6IsCore, dk6Meta]
    rw [hmv_s]
    by_cases hca : c = ant.toNat
    · subst hca; rw [List.getElem?_set_self hi33, Option.getD_some]; exact bv32_or_core_ne0 _
    · rw [List.getElem?_set_ne (by change 4224 + 33 * mv.toNat + ant.toNat ≠ _; omega)]
      have h1 := hmono c hc hcr; dsimp only [dk6IsCore, dk6Meta] at h1; rwa [hmv_j] at h1
  · intro hinv0 c hc1 hc2 hcr
    have hmv_j : (scrj[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
      rw [hikj.2.2.1 fkhMaxV (by unfold fkhMaxV; omega) (Or.inl (by unfold fkhMaxV; omega)), hmv_n]
    have hmv_s : ((scrj.set (4224 + 33 * mv.toNat + ant.toNat)
        (scrj[4224 + 33 * mv.toNat + ant.toNat]'hi33 ||| 2147483648#32))[fkhMaxV]?.getD
        0#32).toNat = mv.toNat := by
      rw [List.getElem?_set_ne (by unfold fkhMaxV; omega), hmv_j]
    dsimp only [dk6IsCore, dk6Meta] at hcr
    rw [hmv_s] at hcr
    by_cases hca : c = ant.toNat
    · subst hca
      exfalso
      have hlrn0 := hcmeta_lrn.mp hlrn
      have ha_lt := ((hinv0.2.1.2.2.1 cid'.toNat (by rw [hnc_n]; exact hcid'_lt)).2.2.2 hlrn0).1
        j.toNat (by rw [← hnant_eq]; exact hj_lt)
      rw [← hant_eq] at ha_lt; omega
    · rw [List.getElem?_set_ne (by change 4224 + 33 * mv.toNat + ant.toNat ≠ _; omega)] at hcr
      refine hhi_eq hinv0 c hc1 hc2 ?_
      dsimp only [dk6IsCore, dk6Meta]; rwa [hmv_j]
  · intro k hk hlt
    rw [hj1] at hk
    have hmv_j : (scrj[fkhMaxV]?.getD 0#32).toNat = mv.toNat := by
      rw [hikj.2.2.1 fkhMaxV (by unfold fkhMaxV; omega) (Or.inl (by unfold fkhMaxV; omega)), hmv_n]
    have hmv_s : ((scrj.set (4224 + 33 * mv.toNat + ant.toNat)
        (scrj[4224 + 33 * mv.toNat + ant.toNat]'hi33 ||| 2147483648#32))[fkhMaxV]?.getD
        0#32).toNat = mv.toNat := by
      rw [List.getElem?_set_ne (by unfold fkhMaxV; omega), hmv_j]
    dsimp only [dk6IsCore, dk6Meta]
    rw [hmv_s]
    by_cases hkj : k < j.toNat
    · by_cases hca : dk6Ant scr0 cid'.toNat k = ant.toNat
      · rw [hca, List.getElem?_set_self hi33, Option.getD_some]; exact bv32_or_core_ne0 _
      · rw [List.getElem?_set_ne (by change 4224 + 33 * mv.toNat + ant.toNat ≠ _; omega)]
        have h1 := hant_j k hkj hlt; dsimp only [dk6IsCore, dk6Meta] at h1; rwa [hmv_j] at h1
    · have hkeq : k = j.toNat := by omega
      subst hkeq; rw [← hant_eq, List.getElem?_set_self hi33, Option.getD_some]
      exact bv32_or_core_ne0 _

end LeanQbe.T.Examples.Kissat.Proofs.Definition
