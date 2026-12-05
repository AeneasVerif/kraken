/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_assign
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_add_ticks
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Views
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Trail
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.C0StepTactics

/-!
# FrameCalc WP Proof for `kitten_assign` (`Proofs.Kitten.kitten_assign`)

Zero `Proof.*` imports, zero `public section`, `set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Kitten

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Src.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Kitten

private theorem k1_asgn_ptr_cloff (kPtr : BitVec 64) {E : KittenSub} (hE : E.Valid) :
    kPtr + BitVec.setWidth 64 ((32 : BitVec 32) + (12 : BitVec 32) * E.mv32 +
        (E.mv32 >>> (1 : Nat)) + (E.mc32 <<< (2 : Nat))) * 4 =
      kPtr + BitVec.ofNat 64 (4 * E.oClOff) := by
  have := kittenSub_effV_bounds hE; have := kittenSub_maxCl_bounds hE
  have := kittenSub_mv32_toNat hE; have := kittenSub_mc32_toNat hE
  unfold KittenSub.oClOff KittenSub.oWLink; grind

private theorem k1_asgn_csz_bits (nant : Nat) (hn : nant ≤ 0xFFFF) :
    let w : BitVec 32 := 1#32 ||| 0x4000#32 ||| (BitVec.ofNat 32 nant <<< 16)
    (w &&& 0x3FFF#32) = 1#32 ∧ (w &&& 0x8000#32) = 0#32 ∧ (w >>> 16).toNat = nant := by
  have hsh_nat : (BitVec.ofNat 32 nant <<< 16).toNat = nant <<< 16 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hor_nat : (1#32 ||| 0x4000#32 ||| (BitVec.ofNat 32 nant <<< 16)).toNat =
      16385 ||| (nant <<< 16) := by
    rw [BitVec.toNat_or, hsh_nat]; rfl
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, ?_⟩
  · rw [BitVec.toNat_and, hor_nat]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, BitVec.toNat_ofNat]
    rcases Nat.lt_or_ge i 14 with hi | hi
    · have hge : ¬ 16 ≤ i := by omega
      simp only [hge, decide_false, Bool.false_and, Bool.or_false]
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
      all_goals first | decide | omega
    · have hpow : 2 ^ 14 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
      have h1 : Nat.testBit (16383 % 2 ^ 32) i = false := Nat.testBit_lt_two_pow (by omega)
      have h2 : Nat.testBit (1 % 2 ^ 32) i = false := Nat.testBit_lt_two_pow (by omega)
      rw [h1, h2]; simp
  · rw [BitVec.toNat_and, hor_nat]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, BitVec.toNat_ofNat]
    by_cases hi : i = 15
    · subst hi
      have h16385 : Nat.testBit 16385 15 = false := by decide
      have h32768 : Nat.testBit (32768 % 2 ^ 32) 15 = true := by decide
      have h0 : Nat.testBit (0 % 2 ^ 32) 15 = false := by decide
      have h15 : ¬ (16 ≤ 15) := by omega
      simp [h16385, h32768, h0, h15]
    · have h32768 : (32768 % 2 ^ 32 : Nat) = 2 ^ 15 := by decide
      rw [h32768, Nat.testBit_two_pow]
      simp [Ne.symm hi]
  · rw [BitVec.toNat_ushiftRight, hor_nat]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
    have hpow : 2 ^ 16 ≤ 2 ^ (16 + i) := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : Nat.testBit 16385 (16 + i) = false := Nat.testBit_lt_two_pow (by omega)
    simp [h1]

private theorem k1_asgn_lvl0_entails {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {lit rsn : BitVec 32}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hsync : KittenTrailSynced ks)
    (hmv : ks.max_v = E.mv32)
    (hlvl0 : ks.lvl = 0#32 → rsn = 0xFFFFFFFF#32 → kittenSemEntails P [lit.toNat])
    (hrsn : rsn = 0xFFFFFFFF#32 ∨
      (rsn.toNat < ks.nc.toNat ∧
       (∀ x ∈ kittenClauseLits ks rsn.toNat, x = lit.toNat ∨ ks.vals[x]? = some 2#8) ∧
       lit.toNat ∈ kittenClauseLits ks rsn.toNat))
    (hk0 : ks.lvl = 0#32) :
    kittenSemEntails P [lit.toNat] := by
  rcases hrsn with rfl | ⟨hrs_nc, hrs_lits, _⟩
  · exact hlvl0 hk0 rfl
  · have hcl := kittenInv_clauses_at hE hinv hmv
    have hwf := hcl.cl_wf rsn.toNat hrs_nc
    refine kittenSemEntails_unit_of_falsified hwf.2.2.1 (fun x hx hx_ne => ?_)
    have hx_val : ks.vals[x]? = some 2#8 := (hrs_lits x hx).resolve_left hx_ne
    have hx_lt : x < 2 * ks.nv.toNat := hwf.2.1 x hx
    obtain ⟨j, hj, hj_trl⟩ := kitten_falsified_to_trail hinv.assign hsync hx_lt hx_val
    have hj_v : (ks.trl[j]?.getD 0#32).toNat / 2 < ks.nv.toNat := by
      rw [hj_trl]; rcases k1_nat_xor1_cases x with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hj_lvl0 : ks.lvlArr[(ks.trl[j]?.getD 0#32).toNat / 2]?.getD 0#32 = 0#32 := by
      have hle := hinv.assign.trl_lvl_le ((ks.trl[j]?.getD 0#32).toNat / 2) hj_v
      rw [hk0] at hle
      apply BitVec.eq_of_toNat_eq
      change (ks.lvlArr[(ks.trl[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0
      simpa using hle
    have hent := (hinv.assign.lvl0_ok j hj hj_lvl0).2.2
    rwa [hj_trl] at hent

private theorem k1_asgn_learn_inv {E : KittenSub} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {lit rsn tk' : BitVec 32} {nant : Nat}
    {ar' units' hdrT' : List (BitVec 32)}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hsync : KittenTrailSynced ks)
    (hmv : ks.max_v = E.mv32) (hlit : lit.toNat < 2 * ks.nv.toNat)
    (hk0 : ks.lvl = 0#32)
    (hrsn : rsn.toNat < ks.nc.toNat)
    (hrsn_lits : ∀ x ∈ kittenClauseLits ks rsn.toNat, x = lit.toNat ∨ ks.vals[x]? = some 2#8)
    (hrsn_mem : lit.toNat ∈ kittenClauseLits ks rsn.toNat)
    (hnc_lt : ks.nc.toNat < E.maxCl) (hnant_le : nant ≤ 0xFFFF)
    (hal_lt : ks.alen.toNat + nant < E.acap)
    (har_len : ar'.length = E.acap)
    (har_pre : ∀ i < ks.alen.toNat, ar'[i]? = ks.arena[i]?)
    (har_ant : ∀ j < nant, (ar'[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat)
    (har_lit : ar'[ks.alen.toNat + nant]? = some lit)
    (hunits_len : units'.length = E.effV)
    (hhdrT_len : hdrT'.length = 7)
    (hhdrT_other : ∀ i < 7, i ≠ 4 → hdrT'[i]? = ks.hdrTail[i]?)
    (hnu_case :
      ((ks.hdrTail[4]?.getD 0#32).toNat < E.effV ∧
        units' = ks.units.set (ks.hdrTail[4]?.getD 0#32).toNat ks.nc ∧
        hdrT' = ks.hdrTail.set 4 (ks.hdrTail[4]?.getD 0#32 + 1#32)) ∨
      (¬ (ks.hdrTail[4]?.getD 0#32).toNat < E.effV ∧
        units' = ks.units ∧ hdrT' = ks.hdrTail)) :
    let enc_na : BitVec 32 := BitVec.ofNat 32 nant
    let ksL : KittenState :=
      { ks with
        nc := ks.nc + 1#32
        alen := BitVec.ofNat 32 (ks.alen.toNat + nant + 1)
        ticks := tk'
        hdrTail := hdrT'
        clOff := ks.clOff.set ks.nc.toNat (BitVec.ofNat 32 (ks.alen.toNat + nant))
        clSz := ks.clSz.set ks.nc.toNat (1#32 ||| 0x4000#32 ||| (enc_na <<< 16))
        units := units'
        arena := ar' }
    KittenInv E.cap P ksL ∧ KittenTrailSynced ksL ∧ kittenTailEq E.cap ks ksL ∧
      kittenSemEntails P [lit.toNat] := by
  have hac_b := kittenSub_acap_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hm_b := kittenSub_effV_bounds hE
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hcsz_b := k1_asgn_csz_bits nant hnant_le
  have hent_lit : kittenSemEntails P [lit.toNat] :=
    k1_asgn_lvl0_entails hE hinv hsync hmv
      (fun _ hrsn_eq => False.elim (by
        have h := congrArg BitVec.toNat hrsn_eq
        simp only [BitVec.toNat_ofNat] at h
        have := hcl.nc_le; have := hmc_b; omega))
      (Or.inr ⟨hrsn, hrsn_lits, hrsn_mem⟩) hk0
  let enc_na : BitVec 32 := BitVec.ofNat 32 nant
  let ksL : KittenState :=
    { ks with
      nc := ks.nc + 1#32
      alen := BitVec.ofNat 32 (ks.alen.toNat + nant + 1)
      ticks := tk'
      hdrTail := hdrT'
      clOff := ks.clOff.set ks.nc.toNat (BitVec.ofNat 32 (ks.alen.toNat + nant))
      clSz := ks.clSz.set ks.nc.toNat (1#32 ||| 0x4000#32 ||| (enc_na <<< 16))
      units := units'
      arena := ar' }
  have hshL : ksL.ShapesOk E :=
    { hsh with
      hdrTail_len := hhdrT_len
      clOff_len := by simp [ksL, hsh.clOff_len]
      clSz_len := by simp [ksL, hsh.clSz_len]
      units_len := hunits_len
      arena_len := har_len }
  have hnc_lt32 : ks.nc.toNat + 1 < 2 ^ 32 := by have := hcl.nc_le; omega
  have hal_lt32 : ks.alen.toNat + nant + 1 < 2 ^ 32 := by
    unfold LeanQbe.T.Examples.Kissat.Ref.dimacsBound at hac_b; omega
  have hncL : ksL.nc.toNat = ks.nc.toNat + 1 := by
    dsimp only [ksL]; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have halL : ksL.alen.toNat = ks.alen.toNat + nant + 1 := by
    dsimp only [ksL]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hal_lt32]
  have hoff_old : ∀ cid < ks.nc.toNat,
      kittenClauseOff ksL cid = kittenClauseOff ks cid ∧
      kittenClauseSize ksL cid = kittenClauseSize ks cid ∧
      ksL.clSz[cid]? = ks.clSz[cid]? := fun cid hcid => by
    unfold kittenClauseOff kittenClauseSize; dsimp only [ksL]
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact ⟨rfl, rfl, rfl⟩
  have hlits_old : ∀ cid < ks.nc.toNat,
      kittenClauseLits ksL cid = kittenClauseLits ks cid := fun cid hcid => by
    obtain ⟨ho, hs, _⟩ := hoff_old cid hcid
    have hwf := hcl.cl_wf cid hcid
    unfold kittenClauseLits; rw [ho, hs]
    congr 1; apply List.ext_getElem?
    intro j
    by_cases hj : j < kittenClauseSize ks cid
    · simp only [List.getElem?_take, List.getElem?_drop, hj, ↓reduceIte]
      exact har_pre (kittenClauseOff ks cid + j) (by have := hwf.1; omega)
    · simp only [List.getElem?_take, hj, ↓reduceIte]
  have hoff_new : kittenClauseOff ksL ks.nc.toNat = ks.alen.toNat + nant := by
    unfold kittenClauseOff; dsimp only [ksL]
    rw [List.getElem?_set_self (by rw [hsh.clOff_len]; exact hnc_lt), Option.getD_some,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcsz_new : ksL.clSz[ks.nc.toNat]?.getD 0#32 =
      1#32 ||| 0x4000#32 ||| (enc_na <<< 16) := by
    dsimp only [ksL]
    rw [List.getElem?_set_self (by rw [hsh.clSz_len]; exact hnc_lt), Option.getD_some]
  have hsz_new : kittenClauseSize ksL ks.nc.toNat = 1 := by
    unfold kittenClauseSize; rw [hcsz_new, hcsz_b.1]; rfl
  have hlits_new : kittenClauseLits ksL ks.nc.toNat = [lit.toNat] := by
    unfold kittenClauseLits; rw [hoff_new, hsz_new]
    have htake : (ksL.arena.drop (ks.alen.toNat + nant)).take 1 = [lit] := by
      apply List.ext_getElem?
      intro j
      rcases j with _ | j
      · simp only [List.getElem?_take, List.getElem?_drop, Nat.zero_lt_one, ↓reduceIte,
          Nat.add_zero, List.getElem?_cons_zero]
        exact har_lit
      · simp only [List.getElem?_take, List.getElem?_drop]
        split
        · omega
        · simp
    rw [htake]; rfl
  have hcl_wfL : ∀ cid < ksL.nc.toNat,
      kittenClauseOff ksL cid + kittenClauseSize ksL cid ≤ ksL.alen.toNat ∧
      (∀ l ∈ kittenClauseLits ksL cid, l < 2 * ksL.nv.toNat) ∧
      kittenSemEntails P (kittenClauseLits ksL cid) ∧
      ((ksL.clSz[cid]?.getD 0#32 &&& 0x8000#32) = 0#32) ∧
      ((ksL.clSz[cid]?.getD 0#32 &&& 0x4000#32) ≠ 0#32 →
        let nant := (ksL.clSz[cid]?.getD 0#32 >>> 16).toNat
        nant ≤ kittenClauseOff ksL cid ∧
        (∀ c1 < cid, kittenClauseOff ksL c1 + kittenClauseSize ksL c1 ≤
          kittenClauseOff ksL cid - nant) ∧
        ∀ j < nant, (ksL.arena[kittenClauseOff ksL cid - nant + j]?.getD 0#32).toNat < cid) := by
    intro cid hcid
    rw [hncL] at hcid
    by_cases hlt : cid < ks.nc.toNat
    · obtain ⟨ho, hs, hcsz⟩ := hoff_old cid hlt
      have hwf := hcl.cl_wf cid hlt
      rw [hlits_old cid hlt, ho, hs, hcsz]
      refine ⟨by omega, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, fun hlrn => ?_⟩
      obtain ⟨ha1, ha2, ha3⟩ := hwf.2.2.2.2 hlrn
      refine ⟨ha1, fun c1 hc1 => ?_, fun j hj => ?_⟩
      · obtain ⟨ho1, hs1, _⟩ := hoff_old c1 (by omega)
        rw [ho1, hs1]; exact ha2 c1 hc1
      · have har_i : ksL.arena[kittenClauseOff ks cid -
            (ks.clSz[cid]?.getD 0#32 >>> 16).toNat + j]? =
            ks.arena[kittenClauseOff ks cid - (ks.clSz[cid]?.getD 0#32 >>> 16).toNat + j]? := by
          apply har_pre
          have := hwf.1; omega
        rw [har_i]; exact ha3 j hj
    · have hcid_eq : cid = ks.nc.toNat := by omega
      subst hcid_eq
      rw [hoff_new, hsz_new, halL, hlits_new, hcsz_new]
      refine ⟨Nat.le_refl _, fun l hl => by
        rw [List.mem_singleton] at hl; rw [hl]; exact hlit, hent_lit, hcsz_b.2.1, fun _ => ?_⟩
      rw [hcsz_b.2.2]
      refine ⟨by omega, fun c1 hc1 => ?_, fun j hj => ?_⟩
      · obtain ⟨ho1, hs1, _⟩ := hoff_old c1 hc1
        rw [ho1, hs1, Nat.add_sub_cancel]
        exact (hcl.cl_wf c1 hc1).1
      · rw [Nat.add_sub_cancel]
        exact har_ant j hj
  have hhdrT_eq : ksL.hdrTail = hdrT' := rfl
  have hunits_eq : ksL.units = units' := rfl
  have hclL : KittenClausesOk E P ksL :=
    { hcl with
      nc_le := by omega
      alen_le := by omega
      nunits_le := by
        rw [hhdrT_eq]
        rcases hnu_case with ⟨hnu, _, hht⟩ | ⟨_, _, hht⟩
        · rw [hht, List.getElem?_set_self (by rw [hsh.hdrTail_len]; omega), Option.getD_some]
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [hht]; exact hcl.nunits_le
      cl_wf := hcl_wfL
      cl_mono := fun c1 c2 hc1 hc2 => by
        rw [hncL] at hc2
        obtain ⟨ho1, hs1, _⟩ := hoff_old c1 (by omega)
        rw [ho1, hs1]
        by_cases hc2_lt : c2 < ks.nc.toNat
        · obtain ⟨ho2, _, _⟩ := hoff_old c2 hc2_lt
          rw [ho2]; exact hcl.cl_mono c1 c2 hc1 hc2_lt
        · have hc2_eq : c2 = ks.nc.toNat := by omega
          subst hc2_eq; rw [hoff_new]
          have := (hcl.cl_wf c1 (by omega)).1; omega
      units_ok := fun i hi => by
        rw [hhdrT_eq] at hi
        rw [hunits_eq]
        rcases hnu_case with ⟨hnu, hu, hht⟩ | ⟨_, hu, hht⟩
        · rw [hht, List.getElem?_set_self (by rw [hsh.hdrTail_len]; omega),
            Option.getD_some] at hi
          have hnu_n : (ks.hdrTail[4]?.getD 0#32 + 1#32).toNat =
              (ks.hdrTail[4]?.getD 0#32).toNat + 1 := by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [hnu_n] at hi
          rw [hu]
          by_cases hi_old : i < (ks.hdrTail[4]?.getD 0#32).toNat
          · rw [List.getElem?_set_ne (by omega)]
            obtain ⟨hu1, hu2⟩ := hcl.units_ok i hi_old
            refine ⟨by rw [hncL]; omega, ?_⟩
            rw [(hoff_old _ hu1).2.1]; exact hu2
          · have hi_eq : i = (ks.hdrTail[4]?.getD 0#32).toNat := by omega
            subst hi_eq
            rw [List.getElem?_set_self (by rw [hsh.units_len]; exact hnu), Option.getD_some]
            exact ⟨by rw [hncL]; omega, hsz_new⟩
        · rw [hht] at hi; rw [hu]
          obtain ⟨hu1, hu2⟩ := hcl.units_ok i hi
          exact ⟨by rw [hncL]; omega, by rw [(hoff_old _ hu1).2.1]; exact hu2⟩
      fail_cid_ok := by
        rw [hhdrT_eq, hhdrT_other 1 (by omega) (by omega)]
        rcases hcl.fail_cid_ok with h | h
        · left; exact h
        · right; rw [hncL]; omega }
  have hwaL : KittenWatchesOk ksL := by
    obtain ⟨chains, wslot, h1, h2, h3, h4, h5⟩ := hinv.watches
    let wslot' : Nat → Nat := fun w => if w / 2 < ks.nc.toNat then wslot w else w % 2
    refine ⟨chains, wslot', h1, h2, fun cid hcid => ?_, ?_, ?_⟩
    · by_cases hcid_old : cid < ks.nc.toNat
      · have he : (2 * cid) / 2 < ks.nc.toNat := by omega
        have ho : (2 * cid + 1) / 2 < ks.nc.toNat := by omega
        dsimp only [wslot']; simp only [he, ho, ↓reduceIte]
        exact h3 cid hcid_old
      · have hne : ¬ (2 * cid) / 2 < ks.nc.toNat := by omega
        have hno : ¬ (2 * cid + 1) / 2 < ks.nc.toNat := by omega
        dsimp only [wslot']; simp only [eq_false hne, eq_false hno, ↓reduceIte]; omega
    · exact h4
    · intro l hl w hw
      obtain ⟨hw_nc, hsz2, hsl, hwb1, hwb2, hwb3, hwb4⟩ := h5 l hl w hw
      have hw_lt : w / 2 < ks.nc.toNat := by omega
      have hws_eq : wslot' w = wslot w := by dsimp only [wslot']; simp only [hw_lt, ↓reduceIte]
      obtain ⟨ho, hs, _⟩ := hoff_old (w / 2) hw_lt
      have hws_lt2 : wslot w < 2 := by
        have hsum := h3 (w / 2) hw_lt
        rcases Nat.mod_two_eq_zero_or_one w with hw2 | hw2
        · have he : 2 * (w / 2) = w := by omega
          rw [he] at hsum; omega
        · have ho : 2 * (w / 2) + 1 = w := by omega
          rw [ho] at hsum; omega
      have har_s : ksL.arena[kittenClauseOff ksL (w / 2) + wslot' w]? =
          ks.arena[kittenClauseOff ks (w / 2) + wslot w]? := by
        rw [ho, hws_eq]; apply har_pre
        have hwf := hcl.cl_wf (w / 2) hw_lt
        omega
      refine ⟨by rw [hncL]; omega, by rw [hs]; exact hsz2, by rw [har_s]; exact hsl,
        hwb1, by rw [hlits_old (w / 2) hw_lt]; exact hwb2, by rw [hs]; exact hwb3, fun hs2 => ?_⟩
      rw [hs] at hs2
      have hwb4' := hwb4 hs2
      have har_s1 : ksL.arena[kittenClauseOff ksL (w / 2) + (wslot' w ^^^ 1)]? =
          ks.arena[kittenClauseOff ks (w / 2) + (wslot w ^^^ 1)]? := by
        rw [ho, hws_eq]; apply har_pre
        have hwf := hcl.cl_wf (w / 2) hw_lt
        have hw_s : wslot w ^^^ 1 < 2 := by
          rcases (show wslot w = 0 ∨ wslot w = 1 by omega) with h | h <;> simp [h]
        omega
      rw [har_s1]; exact hwb4'
  have hrsnL : KittenReasonOk ksL := fun i hi => by
    rcases hinv.reasons i hi with h | ⟨hr1, hr2, hr3⟩
    · left; exact h
    · right; refine ⟨by rw [hncL]; exact Nat.lt_succ_of_lt hr1, ?_, ?_⟩
      · rw [hlits_old _ hr1]; exact hr2
      · rw [hlits_old _ hr1]; exact hr3
  have hasgnL : KittenBaseAssignOk P ksL :=
    ⟨hinv.assign.trl_end_le, hinv.assign.prop_le, hinv.assign.unass_eq,
      hinv.assign.vals_dom, hinv.assign.vals_neg_iff, hinv.assign.vals_nz_iff_trl,
      hinv.assign.trl_nodup, hinv.assign.trl_lt, hinv.assign.trl_lvl_le,
      hinv.assign.unass_lvl_zero, hinv.assign.trl_lvl_mono, hinv.assign.dec_earliest,
      hinv.assign.lvl0_ok⟩
  have hinvL : KittenInv E.cap P ksL :=
    kittenInv_of_sub hE hshL hclL hwaL hasgnL hrsnL
  have htailL : kittenTailEq E.cap ks ksL := by
    refine ⟨rfl, rfl, fun v _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  exact ⟨hinvL, hsync, htailL, hent_lit⟩

private structure K1AsgnMidOk (E : KittenSub) (P : (Nat → Bool) → Prop) (kPtr : BitVec 64)
    (ks ksB : KittenState) (lit rsn stored_rsn : BitVec 32) : Prop where
  nv_eq : ksB.nv = ks.nv
  lvl_eq : ksB.lvl = ks.lvl
  prop_eq : ksB.prop = ks.prop
  te_eq : ksB.trl_end = ks.trl_end
  un_eq : ksB.unass = ks.unass
  inc_eq : ksB.incons = ks.incons
  na_eq : ksB.nassump = ks.nassump
  ass_eq : ksB.assump = ks.assump
  st_eq : ksB.status = ks.status
  neq_eq : ksB.neq = ks.neq
  mv_eq : ksB.max_v = ks.max_v
  mc_eq : ksB.max_cl = ks.max_cl
  lvlA_eq : ksB.lvlArr = ks.lvlArr
  rsnA_eq : ksB.rsn = ks.rsn
  trlA_eq : ksB.trl = ks.trl
  flA_eq : ksB.flags = ks.flags
  valsA_eq : ksB.vals = ks.vals
  rest_eq : kittenAssignRest E kPtr ksB = kittenAssignRest E kPtr ks
  nc_ge : ks.nc.toNat ≤ ksB.nc.toNat
  al_ge : ks.alen.toNat ≤ ksB.alen.toNat
  inv : KittenInv E.cap P ksB
  sync : KittenTrailSynced ksB
  tail : kittenTailEq E.cap ks ksB
  lvl0_ent : ksB.lvl = 0#32 → kittenSemEntails P [lit.toNat]
  dec : 0 < ksB.lvl.toNat → stored_rsn = 0xFFFFFFFF#32 →
    ∀ i < ksB.trl_end.toNat,
      ksB.lvlArr[(ksB.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32 ≠ ksB.lvl
  rsn_ok : stored_rsn = 0xFFFFFFFF#32 ∨
    (stored_rsn.toNat < ksB.nc.toNat ∧ lit.toNat ∈ kittenClauseLits ksB stored_rsn.toNat ∧
      ∀ x ∈ kittenClauseLits ksB stored_rsn.toNat, x ≠ lit.toNat →
        ∃ j < ksB.trl_end.toNat, (ksB.trl[j]?.getD 0#32).toNat = x ^^^ 1)
  non_lvl0 : ks.lvl ≠ 0#32 ∨ rsn = 0xFFFFFFFF#32 → ksB = ks ∧ stored_rsn = rsn
  prop_pres : KittenPropPreserved ks ksB
  whead_eq : ksB.whead = ks.whead
  wnext_eq : ksB.wnext = ks.wnext
  wblit_eq : ksB.wblit = ks.wblit
  wtail_eq : ksB.wtail = ks.wtail
  rsn_ne : rsn ≠ 0xFFFFFFFF#32 → stored_rsn ≠ 0xFFFFFFFF#32
  clOff_old : ∀ c < ks.nc.toNat, ksB.clOff[c]? = ks.clOff[c]?
  clSz_old : ∀ c < ks.nc.toNat, ksB.clSz[c]? = ks.clSz[c]?
  arena_old : ∀ j < ks.alen.toNat, ksB.arena[j]? = ks.arena[j]?
  nunits_ge : (ks.hdrTail[4]?.getD 0#32).toNat ≤ (ksB.hdrTail[4]?.getD 0#32).toNat

private theorem k1_asgn_post_of_step {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks ksB : KittenState} {lit rsn stored_rsn : BitVec 32}
    (hE : E.Valid) (hlit : lit.toNat < 2 * ks.nv.toNat) (hte : ks.trl_end.toNat < ks.nv.toNat)
    (hun : ks.vals[lit.toNat]? = some 0#8)
    (hmvB : ksB.max_v = E.mv32)
    (hmid : K1AsgnMidOk E P kPtr ks ksB lit rsn stored_rsn) :
    KittenAssignPost E P ks (kittenAssignStep ksB lit stored_rsn) lit rsn := by
  have hshB := kittenInv_shapes_at hE hmid.inv hmvB
  have hnvB := (kittenInv_clauses_at hE hmid.inv hmvB).nv_le
  have hv := k1_bv32_div2_lt hlit
  have ⟨hinv', hsync'⟩ := kittenAssignStep_preserves_inv hE.1 hmid.inv hmid.sync
    (by rw [hmid.nv_eq]; exact hlit) (by rw [hmid.valsA_eq]; exact hun)
    hmid.lvl0_ent hmid.dec hmid.rsn_ok
  have htail' : kittenTailEq E.cap ks (kittenAssignStep ksB lit stored_rsn) :=
    kittenTailEq_trans hmid.tail
      (kittenTailEq_of_assignStep lit stored_rsn (by rw [hmid.nv_eq]; exact hlit))
  refine
    { inv := hinv'
      sync := hsync'
      tail := htail'
      step_non_lvl0 := fun hcond => by
        obtain ⟨rfl, rfl⟩ := hmid.non_lvl0 hcond; rfl
      nv_eq := hmid.nv_eq
      lvl_eq := hmid.lvl_eq
      prop_eq := hmid.prop_eq
      te_eq := by dsimp only [kittenAssignStep]; rw [hmid.te_eq]
      nc_ge := hmid.nc_ge
      alen_ge := hmid.al_ge
      incons_eq := hmid.inc_eq
      nassump_eq := hmid.na_eq
      assump_eq := hmid.ass_eq
      status_eq := hmid.st_eq
      neq_eq := hmid.neq_eq
      trl_old := fun i hi => by
        dsimp only [kittenAssignStep]
        rw [hmid.trlA_eq, hmid.te_eq]
        exact List.getElem?_set_ne (by omega)
      trl_new := by
        dsimp only [kittenAssignStep]
        rw [hmid.te_eq, List.getElem?_set_self (by
          rw [hshB.trl_len]; have := (kittenInv_clauses_at hE hmid.inv hmvB).nv_le
          rw [hmid.nv_eq] at this; omega)]
      lvl_old := fun v hv1 hne => by
        dsimp only [kittenAssignStep]
        rw [hmid.lvlA_eq]
        exact List.getElem?_set_ne hne.symm
      lvl_new := by
        dsimp only [kittenAssignStep]
        rw [hmid.lvlA_eq, hmid.lvl_eq,
          List.getElem?_set_self (by
            rw [← hmid.lvlA_eq, hshB.lvlArr_len]; exact Nat.lt_of_lt_of_le hv.2 (by
              rw [← hmid.nv_eq]; exact hnvB))]
      rsn_old := fun v hv1 hne => by
        dsimp only [kittenAssignStep]
        rw [hmid.rsnA_eq]
        exact List.getElem?_set_ne hne.symm
      prop_pres := kittenPropPreserved_trans hmid.prop_pres
        ⟨rfl, Nat.le_refl _, rfl, rfl, Nat.le_refl _, fun _ => ⟨rfl, rfl⟩,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      whead_eq := hmid.whead_eq
      wnext_eq := hmid.wnext_eq
      wblit_eq := hmid.wblit_eq
      wtail_eq := hmid.wtail_eq
      vals_eq := by dsimp only [kittenAssignStep]; rw [hmid.valsA_eq]
      rsn_new_ne := fun hne => by
        dsimp only [kittenAssignStep]
        rw [List.getElem?_set_self (by
          rw [hshB.rsn_len]; exact Nat.lt_of_lt_of_le hv.2 (by rw [← hmid.nv_eq]; exact hnvB)),
          Option.getD_some]
        exact hmid.rsn_ne hne
      clOff_old := hmid.clOff_old
      clSz_old := hmid.clSz_old
      arena_old := hmid.arena_old
      nunits_ge := hmid.nunits_ge }

private theorem k1_asgn_mid_self {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {lit rsn : BitVec 32}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hsync : KittenTrailSynced ks)
    (hmv : ks.max_v = E.mv32)
    (hlvl0 : ks.lvl = 0#32 → rsn = 0xFFFFFFFF#32 → kittenSemEntails P [lit.toNat])
    (hdec : 0 < ks.lvl.toNat → rsn = 0xFFFFFFFF#32 →
      ∀ i < ks.trl_end.toNat, ks.lvlArr[(ks.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32 ≠ ks.lvl)
    (hrsn_or : rsn = 0xFFFFFFFF#32 ∨
      (rsn.toNat < ks.nc.toNat ∧
       (∀ x ∈ kittenClauseLits ks rsn.toNat, x = lit.toNat ∨ ks.vals[x]? = some 2#8) ∧
       lit.toNat ∈ kittenClauseLits ks rsn.toNat)) :
    K1AsgnMidOk E P kPtr ks ks lit rsn rsn :=
  { nv_eq := rfl, lvl_eq := rfl, prop_eq := rfl, te_eq := rfl, un_eq := rfl,
    inc_eq := rfl, na_eq := rfl, ass_eq := rfl, st_eq := rfl, neq_eq := rfl,
    mv_eq := rfl, mc_eq := rfl, lvlA_eq := rfl, rsnA_eq := rfl, trlA_eq := rfl,
    flA_eq := rfl, valsA_eq := rfl, rest_eq := rfl,
    nc_ge := Nat.le_refl _, al_ge := Nat.le_refl _,
    inv := hinv, sync := hsync, tail := kittenTailEq_refl E.cap ks,
    lvl0_ent := fun hk0 => k1_asgn_lvl0_entails hE hinv hsync hmv hlvl0 hrsn_or hk0,
    dec := hdec,
    rsn_ok := by
      rcases hrsn_or with rfl | ⟨hnc, hlits, hmem⟩
      · left; rfl
      · right; refine ⟨hnc, hmem, fun x hx hne => ?_⟩
        have hx2 : ks.vals[x]? = some 2#8 := (hlits x hx).resolve_left hne
        have hwf := (kittenInv_clauses_at hE hinv hmv).cl_wf rsn.toNat hnc
        exact kitten_falsified_to_trail hinv.assign hsync (hwf.2.1 x hx) hx2,
    non_lvl0 := fun _ => ⟨rfl, rfl⟩
    prop_pres := kittenPropPreserved_refl ks
    whead_eq := rfl, wnext_eq := rfl, wblit_eq := rfl, wtail_eq := rfl
    rsn_ne := id
    clOff_old := fun _ _ => rfl
    clSz_old := fun _ _ => rfl
    arena_old := fun _ _ => rfl
    nunits_ge := Nat.le_refl _ }

private def k1AsgnTailMem (E : KittenSub) (kPtr : BitVec 64) (ks ksB : KittenState)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ksB.clOff ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ksB.clSz ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ksB.units ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ksB.arena ⋆
          (kittenAssignRest E kPtr ks ⋆ R))))

private theorem k1_asgn_tail_fold {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks ksB : KittenState} {lit rsn stored_rsn : BitVec 32}
    {lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)} {hdrF flagsF : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hE : E.Valid) (hlit : lit.toNat < 2 * ks.nv.toNat) (hte : ks.trl_end.toNat < ks.nv.toNat)
    (hun : ks.vals[lit.toNat]? = some 0#8) (hmvB : ksB.max_v = E.mv32)
    (hlvl0_eq : lvl0 = ks.lvlArr.set (lit >>> 1).toNat ks.lvl)
    (hvals0_eq : vals0 = (ks.vals.set lit.toNat 1#8).set (lit ^^^ 1#32).toNat 2#8)
    (hmid : K1AsgnMidOk E P kPtr ks ksB lit rsn stored_rsn)
    (hhdr_eq : hdrF = kittenHdrWords (kittenAssignStep ksB lit stored_rsn))
    (hflags_eq : flagsF = (kittenAssignStep ksB lit stored_rsn).flags)
    (hm : (array (t := i32) kPtr hdrF ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn))
            (ks.rsn.set (lit >>> 1).toNat stored_rsn) ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl))
              (ks.trl.set ks.trl_end.toNat lit) ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) flagsF ⋆
                (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                  k1AsgnTailMem E kPtr ks ksB R)))))) m) :
    ∃ ks', KittenAssignPost E P ks ks' lit rsn ∧ (kittenMem E kPtr ks' ⋆ R) m := by
  let ksF := kittenAssignStep ksB lit stored_rsn
  refine ⟨ksF, k1_asgn_post_of_step hE hlit hte hun hmvB hmid, ?_⟩
  rw [kittenMem_eq_assign]; simp only [sep_assoc]
  have hrest_eq : kittenAssignRest E kPtr ksF = kittenAssignRest E kPtr ks := by
    rw [← hmid.rest_eq]; rfl
  have hlvl_eq : ksF.lvlArr = lvl0 := by
    rw [hlvl0_eq]; dsimp only [ksF, kittenAssignStep]; rw [hmid.lvlA_eq, hmid.lvl_eq]
  have hvals_eq : ksF.vals = vals0 := by
    rw [hvals0_eq]; dsimp only [ksF, kittenAssignStep]; rw [hmid.valsA_eq]
  have hrsn_eq : ksF.rsn = ks.rsn.set (lit >>> 1).toNat stored_rsn := by
    dsimp only [ksF, kittenAssignStep]; rw [hmid.rsnA_eq]
  have htrl_eq : ksF.trl = ks.trl.set ks.trl_end.toNat lit := by
    dsimp only [ksF, kittenAssignStep]; rw [hmid.trlA_eq, hmid.te_eq]
  have hco_eq : ksF.clOff = ksB.clOff := rfl
  have hcs_eq : ksF.clSz = ksB.clSz := rfl
  have hun_eq : ksF.units = ksB.units := rfl
  have har_eq : ksF.arena = ksB.arena := rfl
  rw [← hhdr_eq, hlvl_eq, hrsn_eq, htrl_eq, ← hflags_eq, hvals_eq,
    hco_eq, hcs_eq, hun_eq, har_eq, hrest_eq]
  exact hm

private theorem k1_asgn_tail_wp {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks ksB : KittenState} {lit rsn stored_rsn : BitVec 32}
    {lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    (hE : E.Valid) (hlit : lit.toNat < 2 * ks.nv.toNat) (hte : ks.trl_end.toNat < ks.nv.toNat)
    (hun : ks.vals[lit.toNat]? = some 0#8) (hmvB : ksB.max_v = E.mv32)
    (hlvl0_eq : lvl0 = ks.lvlArr.set (lit >>> 1).toNat ks.lvl)
    (hvals0_eq : vals0 = (ks.vals.set lit.toNat 1#8).set (lit ^^^ 1#32).toNat 2#8)
    (hmid : K1AsgnMidOk E P kPtr ks ksB lit rsn stored_rsn)
    (hm : (array (t := i32) kPtr (kittenHdrWords ksB) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                  k1AsgnTailMem E kPtr ks ksB R)))))) m)
    (hQ : ∀ ks' m', KittenAssignPost E P ks ks' lit rsn → (kittenMem E kPtr ks' ⋆ R) m' →
      Q () m') :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var (lit >>> 1), ()) }
         fun p =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
         fun p =>
       Expr.let_
         { sig := [i64, i64], code := OpCode.add i64,
           args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oRsn)), Arg.var p.fst, ()) }
         fun p =>
       Expr.store (Arg.var (t := i32) stored_rsn) (Arg.var p.fst)
         (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ks.trl_end, ()) }
            fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
            fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oTrl)), Arg.var p.fst, ()) }
            fun p =>
          Expr.store (Arg.var (t := i32) lit) (Arg.var p.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 4, ()) }
               fun p =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p.fst, Arg.imm 4, ()) }
               fun p =>
             Expr.let_
               { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var kPtr, Arg.var p.fst, ()) }
               fun p =>
             Expr.let_
               { sig := [i32, i32], code := OpCode.add i32,
                 args := (Arg.var ks.trl_end, Arg.imm 1, ()) }
               fun p_1 =>
             Expr.store (Arg.var (t := i32) p_1.fst) (Arg.var p.fst)
               (Expr.group (sig := [[]])
                  (fun _Js =>
                    Blocks.cons
                      (fun _ =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64,
                            args := (Arg.var (lit >>> 1), ()) }
                          fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p.fst, Arg.imm 4, ()) }
                          fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)),
                              Arg.var p.fst, ()) }
                          fun p =>
                        Expr.load i32 (Arg.var p.fst) fun ld =>
                        Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64,
                            args := (Arg.var (lit >>> 1), ()) }
                          fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p.fst, Arg.imm 4, ()) }
                          fun p =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oFlags)),
                              Arg.var p.fst, ()) }
                          fun p =>
                        Expr.group (sig := [[i32]])
                          (fun _Js =>
                            Blocks.cons
                              (fun p_2 =>
                                Expr.store (Arg.var (t := i32) p_2.fst) (Arg.var p.fst)
                                  (Expr.ret ()))
                              Blocks.nil)
                          (fun Js =>
                            Expr.let_
                              { sig := [i32, i32], code := OpCode.and i32,
                                args := (Arg.var lit, Arg.imm 1, ()) }
                              fun p =>
                            Expr.let_
                              { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool rfl,
                                args := (Arg.var p.fst, Arg.imm 0, ()) }
                              fun p =>
                            Expr.jnz (Arg.var p.fst)
                              (Expr.let_
                                { sig := [i32, i32], code := OpCode.or i32,
                                  args := (Arg.var ld, Arg.imm 1, ()) }
                                fun p => Expr.jump Js.fst (Arg.var p.fst, ()))
                              (Expr.let_
                                { sig := [i32], code := OpCode.not i32,
                                  args := (Arg.imm 1, ()) }
                                fun p =>
                               Expr.let_
                                 { sig := [i32, i32], code := OpCode.and i32,
                                   args := (Arg.var ld, Arg.var p.fst, ()) }
                                 fun p => Expr.jump Js.fst (Arg.var p.fst, ()))))
                      Blocks.nil)
                  (fun Js =>
                    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 5, ()) }
                      fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p.fst, Arg.imm 4, ()) }
                      fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var kPtr, Arg.var p.fst, ()) }
                      fun p =>
                    Expr.load i32 (Arg.var p.fst) fun ld =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                        args := (Arg.var ld, Arg.imm 0, ()) }
                      fun p =>
                    Expr.jnz (Arg.var p.fst)
                      (Expr.let_
                         { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 5, ()) }
                         fun p =>
                       Expr.let_
                         { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var p.fst, Arg.imm 4, ()) }
                         fun p =>
                       Expr.let_
                         { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var kPtr, Arg.var p.fst, ()) }
                         fun p =>
                       Expr.let_
                         { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 5, ()) }
                         fun p_2 =>
                       Expr.let_
                         { sig := [i64, i64], code := OpCode.mul i64,
                           args := (Arg.var p_2.fst, Arg.imm 4, ()) }
                         fun p_3 =>
                       Expr.let_
                         { sig := [i64, i64], code := OpCode.add i64,
                           args := (Arg.var kPtr, Arg.var p_3.fst, ()) }
                         fun p_4 =>
                       Expr.load i32 (Arg.var p_4.fst) fun ld_1 =>
                       Expr.let_
                         { sig := [i32, i32], code := OpCode.sub i32,
                           args := (Arg.var ld_1, Arg.imm 1, ()) }
                         fun p_5 =>
                       Expr.store (Arg.var (t := i32) p_5.fst) (Arg.var p.fst)
                         (Expr.jump Js.fst ()))
                      (Expr.jump Js.fst ())))))) m := by
  have hshB := kittenInv_shapes_at hE hmid.inv hmvB
  have hnvB := (kittenInv_clauses_at hE hmid.inv hmvB).nv_le
  have hv := k1_bv32_div2_lt hlit
  have htrl_lenB : ksB.trl.length = E.effV := hshB.trl_len
  rw [hmid.trlA_eq] at htrl_lenB
  have hnvB' : ks.nv.toNat ≤ E.effV := by rw [← hmid.nv_eq]; exact hnvB
  have hte_lt : ks.trl_end.toNat < ks.trl.length := by rw [htrl_lenB]; omega
  have hrsn_len : ks.rsn.length = E.effV := by rw [← hmid.rsnA_eq]; exact hshB.rsn_len
  have hfl_len : ks.flags.length = E.effV := by rw [← hmid.flA_eq]; exact hshB.flags_len
  have hkhB : (kittenHdrWords ksB).length = 32 := kittenHdrWords_length hshB.hdrTail_len
  have hnv_b : (lit >>> 1).toNat < ks.nv.toNat := hv.2
  have hrsn_b : (lit >>> 1).toNat < ks.rsn.length := by rw [hrsn_len]; omega
  have hfl_b : (lit >>> 1).toNat < ks.flags.length := by rw [hfl_len]; omega
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m0 prsn prsn_h hprsn hm0 m1 ptr ptr_h hptr hm1 m2 phdr phdr_h hphdr hm2
      clear hprsn hptr hphdr hm0 hm1
      clear_value m0 m1 m2
      clear m0 m1
      subst phdr ptr prsn
      let unass' : BitVec 32 := if ks.unass.toNat > 0 then ks.unass - 1#32 else ks.unass
      obtain ⟨ks0, hks0_def⟩ : ∃ ks0 : KittenState, ks0 =
          { ksB with
            rsn := ks.rsn.set (lit >>> 1).toNat stored_rsn
            trl := ks.trl.set ks.trl_end.toNat lit
            trl_end := ks.trl_end + 1#32 } := ⟨_, rfl⟩
      obtain ⟨ksU, hksU_def⟩ : ∃ ksU : KittenState, ksU = { ks0 with unass := unass' } := ⟨_, rfl⟩
      have hkh0 : (kittenHdrWords ks0).length = 32 := by
        rw [hks0_def]; exact kittenHdrWords_length hshB.hdrTail_len
      have h5_0 : (kittenHdrWords ks0)[20 / 4]'(by omega) = ks.unass := by
        have hun_eq : ks0.unass = ks.unass := by rw [hks0_def]; exact hmid.un_eq
        change ks0.unass = ks.unass; exact hun_eq
      have hhdr0 : kittenHdrWords ks0 = (kittenHdrWords ksB).set (16 / 4) (ks.trl_end + 1#32) := by
        rw [hks0_def]; rfl
      have hrsn0_eq : ks0.rsn = ks.rsn.set (lit >>> 1).toNat stored_rsn := by rw [hks0_def]
      have htrl0_eq : ks0.trl = ks.trl.set ks.trl_end.toNat lit := by rw [hks0_def]
      rw [← hhdr0, ← hrsn0_eq, ← htrl0_eq] at hm2
      have hfl_v_eq : (ks.flags[(lit >>> 1).toNat]'(by omega)) =
          ks.flags[(lit >>> 1).toNat]?.getD 0#32 := by
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      let fl := ks.flags[(lit >>> 1).toNat]?.getD 0#32
      let fl' := if (lit &&& (1 : BitVec 32)) ≠ 0 then fl ||| 1 else fl &&& ~~~1
      refine wp_join0 (fun m1 =>
        (array (t := i32) kPtr (kittenHdrWords ksU) ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks0.rsn ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks0.trl ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                  (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                    k1AsgnTailMem E kPtr ks ksB R)))))) m1) ?_ ?_
      · intro J1 m1 hm1
        sym =>
          fsteps_nogrp
          ftactic =>
            refine k1_wp_val_group (fl', ()) ?_ ?_
            · intro J2
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i _ pfl pfl_h hfl_len' hm'
                  clear hfl_len'
                  let ksF := kittenAssignStep ksB lit stored_rsn
                  have hhdr_eq : kittenHdrWords ksU = kittenHdrWords ksF := by
                    simp only [kittenHdrWords, hksU_def, hks0_def, ksF, kittenAssignStep, unass']
                    rw [hmid.te_eq, hmid.un_eq]
                  have hfl_eq : pfl = ksF.flags := by
                    rw [pfl_h]; dsimp only [ksF, kittenAssignStep, fl', fl]; rw [hmid.flA_eq]; rfl
                  rw [hhdr_eq, hrsn0_eq, htrl0_eq] at hm'
                  obtain ⟨ks', hpost, hm_fin⟩ := k1_asgn_tail_fold hE hlit hte hun hmvB
                    hlvl0_eq hvals0_eq hmid rfl hfl_eq hm'
                  exact hQ ks' _ hpost hm_fin
            · intro J2 hJ2
              t_wp_unfold
              by_cases hcond : (lit &&& (1 : BitVec 32)) ≠ 0
              · have hfl_true : (ks.flags[(lit >>> 1).toNat]'(by omega)) ||| 1 = fl' := by
                  dsimp only [fl', fl]; rw [← hfl_v_eq]
                  have hne : (lit &&& (1 : BitVec 32)) ≠ 0 := hcond
                  simp only [hne, not_false_eq_true, ↓reduceIte]
                refine ⟨fun _ => by rw [hfl_true]; dsimp only [vals]; exact hJ2,
                  fun hc => absurd hc hcond⟩
              · have hfl_false : (ks.flags[(lit >>> 1).toNat]'(by omega)) &&& ~~~1 = fl' := by
                  dsimp only [fl', fl]; rw [← hfl_v_eq]
                  have heq : ¬ ((lit &&& (1 : BitVec 32)) ≠ 0) := hcond
                  simp only [eq_false heq, ↓reduceIte]
                refine ⟨fun hc => absurd hc hcond,
                  fun _ => by rw [hfl_false]; dsimp only [vals]; exact hJ2⟩
      · intro J1 hJ1
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i pk5 pk5_h _ hm'
              have hu : ks.unass.toNat > 0 := by rw [← h5_0]; exact hc
              have hu_eq : unass' = ks.unass - 1#32 := by
                dsimp only [unass']; simp only [hu, ↓reduceIte]
              have hpk5 : pk5 = kittenHdrWords ksU := by
                rw [pk5_h]
                change (kittenHdrWords ks0).set (20 / 4) ((kittenHdrWords ks0)[20 / 4]'(by omega) -
                  1#32) = kittenHdrWords ksU
                rw [h5_0]
                simp only [kittenHdrWords, hksU_def, hks0_def, hu_eq]
                rw [hmid.un_eq]; rfl
              rw [hpk5] at hm'; exact hm'
          · ftactic =>
              have hu : ¬ (ks.unass.toNat > 0) := by rw [← h5_0]; exact ‹_›
              have hu_eq : unass' = ks.unass := by
                dsimp only [unass']; simp only [eq_false hu, ↓reduceIte]
              have hpk_u : kittenHdrWords ks0 = kittenHdrWords ksU := by
                simp only [kittenHdrWords, hksU_def, hu_eq]
                rw [hks0_def, hmid.un_eq]
              rw [hpk_u] at hm2; exact hm2

private theorem k1_asgn_seen_of_mem {ks : KittenState} {rsn lit : BitVec 32}
    (hmem : lit.toNat ∈ kittenClauseLits ks rsn.toNat) :
    ∃ k < kittenClauseSize ks rsn.toNat,
      ks.arena[kittenClauseOff ks rsn.toNat + k]?.getD 0#32 = lit := by
  unfold kittenClauseLits at hmem
  rw [List.mem_map] at hmem
  obtain ⟨x, hx_mem, hx_eq⟩ := hmem
  rw [List.mem_iff_getElem] at hx_mem
  obtain ⟨k, hk_lt, hk_get⟩ := hx_mem
  have hlen_td : ((ks.arena.drop (kittenClauseOff ks rsn.toNat)).take
      (kittenClauseSize ks rsn.toNat)).length =
      min (kittenClauseSize ks rsn.toNat)
        (ks.arena.length - kittenClauseOff ks rsn.toNat) := by
    rw [List.length_take, List.length_drop]
  have hlt_sz : k < kittenClauseSize ks rsn.toNat := by omega
  refine ⟨k, hlt_sz, ?_⟩
  rw [List.getElem_take, List.getElem_drop] at hk_get
  have hx_v : ks.arena[kittenClauseOff ks rsn.toNat + k]? = some x := by
    rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some hk_get
  rw [hx_v, Option.getD_some]
  exact BitVec.eq_of_toNat_eq hx_eq

private theorem k1_asgn_orsn_ok {E : KittenSub} {P : (Nat → Bool) → Prop} {ks : KittenState}
    {rsn lit : BitVec 32}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hsync : KittenTrailSynced ks)
    (hmv : ks.max_v = E.mv32)
    (hrsn : rsn.toNat < ks.nc.toNat)
    (hlits : ∀ x ∈ kittenClauseLits ks rsn.toNat, x = lit.toNat ∨ ks.vals[x]? = some 2#8)
    {k : Nat} (hk : k < kittenClauseSize ks rsn.toNat)
    {ol : BitVec 32} (hol_eq : ol = ks.arena[kittenClauseOff ks rsn.toNat + k]?.getD 0#32)
    (hne : ol ≠ lit) :
    ol.toNat < 2 * ks.nv.toNat ∧ (ol >>> 1).toNat < ks.rsn.length ∧
      (ks.rsn[(ol >>> 1).toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
        (ks.rsn[(ol >>> 1).toNat]?.getD 0xFFFFFFFF#32).toNat < ks.nc.toNat) := by
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hwf := hcl.cl_wf rsn.toNat hrsn
  have hmem : ol.toNat ∈ kittenClauseLits ks rsn.toNat := by
    unfold kittenClauseLits; rw [List.mem_map]
    refine ⟨ol, ?_, rfl⟩
    have hlt_ar : kittenClauseOff ks rsn.toNat + k < ks.arena.length := by
      rw [hsh.arena_len]; have := hcl.alen_le; omega
    rw [List.mem_iff_getElem]
    refine ⟨k, ?_, ?_⟩
    · rw [List.length_take, List.length_drop]; omega
    · rw [List.getElem_take, List.getElem_drop, hol_eq,
        List.getElem?_eq_getElem hlt_ar, Option.getD_some]
  have hol_lt : ol.toNat < 2 * ks.nv.toNat := hwf.2.1 ol.toNat hmem
  have hv_lt := k1_bv32_div2_lt hol_lt
  have hrsn_lt : (ol >>> 1).toNat < ks.rsn.length := by
    rw [hsh.rsn_len]; have := hcl.nv_le; omega
  refine ⟨hol_lt, hrsn_lt, fun hne_rs => ?_⟩
  have hne_nat : ol.toNat ≠ lit.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  have hval2 : ks.vals[ol.toNat]? = some 2#8 := (hlits ol.toNat hmem).resolve_left hne_nat
  obtain ⟨j, hj_lt, hj_trl⟩ := kitten_falsified_to_trail hinv.assign hsync hol_lt hval2
  have hdiv_j : (ks.trl[j]?.getD 0#32).toNat / 2 = (ol >>> 1).toNat := by
    rw [hj_trl, hv_lt.1]
    rcases k1_nat_xor1_cases ol.toNat with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  rcases hinv.reasons j hj_lt with h1 | ⟨h2, _, _⟩
  · rw [hdiv_j] at h1; exact absurd h1 hne_rs
  · rw [hdiv_j] at h2; exact h2

private theorem k1_asgn_p1 {X Y Z : Mem 64 → Prop} :
    (X ⋆ (Y ⋆ Z)) = (Y ⋆ (X ⋆ Z)) := by
  rw [← sep_assoc, sep_comm X Y, sep_assoc]

private theorem k1_asgn_p2 {X0 X1 X2 Z : Mem 64 → Prop} :
    (X0 ⋆ (X1 ⋆ (X2 ⋆ Z))) = (X2 ⋆ (X0 ⋆ (X1 ⋆ Z))) := by
  rw [k1_asgn_p1 (X := X1), k1_asgn_p1]

private theorem k1_asgn_p3 {X0 X1 X2 X3 Z : Mem 64 → Prop} :
    (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ Z)))) = (X3 ⋆ (X0 ⋆ (X1 ⋆ (X2 ⋆ Z)))) := by
  rw [k1_asgn_p1 (X := X2), k1_asgn_p1 (X := X1), k1_asgn_p1]

private theorem k1_asgn_p4 {X0 X1 X2 X3 X4 Z : Mem 64 → Prop} :
    (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ Z))))) = (X4 ⋆ (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ Z))))) := by
  rw [k1_asgn_p3 (X0 := X1), k1_asgn_p1]

private theorem k1_asgn_p5 {X0 X1 X2 X3 X4 X5 Z : Mem 64 → Prop} :
    (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ Z)))))) =
      (X5 ⋆ (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ Z)))))) := by
  rw [k1_asgn_p1 (X := X4), k1_asgn_p3 (X0 := X1), k1_asgn_p1]

private theorem k1_asgn_p6 {X0 X1 X2 X3 X4 X5 X6 Z : Mem 64 → Prop} :
    (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ Z))))))) =
      (X6 ⋆ (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ Z))))))) := by
  rw [k1_asgn_p5 (X0 := X1), k1_asgn_p1]

private theorem k1_asgn_learn_perm {X0 X1 X2 X3 X4 X5 X6 X7 X8 Z : Mem 64 → Prop} :
    (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ (X7 ⋆ (X8 ⋆ Z))))))))) =
      (X5 ⋆ (X6 ⋆ (X8 ⋆ (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X7 ⋆ Z))))))))) := by
  rw [k1_asgn_p5]; congr 1; rw [k1_asgn_p5]; congr 1; exact k1_asgn_p6

private def k1AsgnLearnRest (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (lvl0 : List (BitVec 32)) (vals0 : List (BitVec 8)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
          (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
              (kittenAssignRest E kPtr ks ⋆ R))))))

private theorem k1_asgn_to_learn {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) kPtr (kittenHdrWords ks) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
              (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                k1AsgnTailMem E kPtr ks ks R)))))) m) :
    (array (t := i32) kPtr (kittenHdrWords ks) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
            k1AsgnLearnRest E kPtr ks lvl0 vals0 R)))) m := by
  dsimp only [k1AsgnTailMem] at hm
  dsimp only [k1AsgnLearnRest]
  have heq :
      (array (t := i32) kPtr (kittenHdrWords ks) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                          (kittenAssignRest E kPtr ks ⋆ R))))))))))) =
      (array (t := i32) kPtr (kittenHdrWords ks) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                      (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
                          (kittenAssignRest E kPtr ks ⋆ R))))))))))) := by
    congr 1; exact k1_asgn_learn_perm
  exact heq ▸ hm

private def k1AsgnWhileRest (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (lvl0 : List (BitVec 32)) (vals0 : List (BitVec 8)) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) kPtr (kittenHdrWords ks) ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
              (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
                  (kittenAssignRest E kPtr ks ⋆ R))))))))

private theorem k1_asgn_learn_while_eq {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)} {ar : List (BitVec 32)}
    {R : Mem 64 → Prop} :
    (array (t := i32) kPtr (kittenHdrWords ks) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar ⋆
            k1AsgnLearnRest E kPtr ks lvl0 vals0 R)))) =
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar ⋆
        k1AsgnWhileRest E kPtr ks lvl0 vals0 R)) := by
  dsimp only [k1AsgnLearnRest, k1AsgnWhileRest]
  rw [k1_asgn_p1 (X := array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0)]
  rw [k1_asgn_p4 (X0 := array (t := i32) kPtr (kittenHdrWords ks))]
  congr 1
  exact k1_asgn_p3 (X0 := array (t := i32) kPtr (kittenHdrWords ks))

private theorem k1_asgn_learn_to_while {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)} {ar : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) kPtr (kittenHdrWords ks) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar ⋆
            k1AsgnLearnRest E kPtr ks lvl0 vals0 R)))) m) :
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar ⋆
        k1AsgnWhileRest E kPtr ks lvl0 vals0 R)) m :=
  k1_asgn_learn_while_eq ▸ hm

private theorem k1_asgn_while_to_learn {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)} {ar : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar ⋆
        k1AsgnWhileRest E kPtr ks lvl0 vals0 R)) m) :
    (array (t := i32) kPtr (kittenHdrWords ks) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar ⋆
            k1AsgnLearnRest E kPtr ks lvl0 vals0 R)))) m :=
  k1_asgn_learn_while_eq.symm ▸ hm

private def k1AsgnPreRest (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
        k1AsgnTailMem E kPtr ks ks R))

private theorem k1_asgn_mem_to_pre {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (kittenMem E kPtr ks ⋆ R) m) :
    (array (t := i32) kPtr (kittenHdrWords ks) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
        (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
          k1AsgnPreRest E kPtr ks R))) m := by
  simp only [kittenMem_eq_assign, sep_assoc] at hm
  dsimp only [k1AsgnPreRest, k1AsgnTailMem]
  have heq :
      (array (t := i32) kPtr (kittenHdrWords ks) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                          (kittenAssignRest E kPtr ks ⋆ R))))))))))) =
      (array (t := i32) kPtr (kittenHdrWords ks) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks.lvlArr ⋆
          (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks.vals ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ks.arena ⋆
                          (kittenAssignRest E kPtr ks ⋆ R))))))))))) := by
    congr 1; congr 1
    exact k1_asgn_p3 (X0 := array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn)
  exact heq ▸ hm

private theorem k1_asgn_pre_to_mid {E : KittenSub} {kPtr : BitVec 64} {ks : KittenState}
    {lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) kPtr (kittenHdrWords ks) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
        (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
          k1AsgnPreRest E kPtr ks R))) m) :
    (array (t := i32) kPtr (kittenHdrWords ks) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
              (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                k1AsgnTailMem E kPtr ks ks R)))))) m := by
  dsimp only [k1AsgnPreRest] at hm
  have heq :
      (array (t := i32) kPtr (kittenHdrWords ks) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
          (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                  k1AsgnTailMem E kPtr ks ks R)))))) =
      (array (t := i32) kPtr (kittenHdrWords ks) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                  k1AsgnTailMem E kPtr ks ks R)))))) := by
    congr 1; congr 1
    exact (k1_asgn_p3 (X0 := array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn)).symm
  exact heq ▸ hm

private theorem k1_asgn_p7 {X0 X1 X2 X3 X4 X5 X6 X7 Z : Mem 64 → Prop} :
    (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ (X7 ⋆ Z)))))))) =
      (X7 ⋆ (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ Z)))))))) := by
  rw [k1_asgn_p6 (X0 := X1), k1_asgn_p1]

private theorem k1_asgn_learn_to_mem {E : KittenSub} {kPtr : BitVec 64} {ks ksBT : KittenState}
    {lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    (hlvl : ksBT.lvlArr = lvl0) (hrsn : ksBT.rsn = ks.rsn) (htrl : ksBT.trl = ks.trl)
    (hfl : ksBT.flags = ks.flags) (hvals : ksBT.vals = vals0) (hun : ksBT.units = ks.units)
    (hrest : kittenAssignRest E kPtr ksBT = kittenAssignRest E kPtr ks)
    (hm : (array (t := i32) kPtr (kittenHdrWords ksBT) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ksBT.clOff ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ksBT.clSz ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ksBT.arena ⋆
            k1AsgnLearnRest E kPtr ks lvl0 vals0 R)))) m) :
    (kittenMem E kPtr ksBT ⋆ R) m := by
  dsimp only [k1AsgnLearnRest] at hm
  rw [← hlvl, ← hrsn, ← htrl, ← hfl, ← hvals, ← hun, ← hrest] at hm
  simp only [kittenMem_eq_assign, sep_assoc]
  have heq :
      (array (t := i32) kPtr (kittenHdrWords ksBT) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ksBT.clOff ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ksBT.clSz ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ksBT.arena ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ksBT.lvlArr ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ksBT.rsn ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ksBT.trl ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ksBT.flags ⋆
                      (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ksBT.vals ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ksBT.units ⋆
                          (kittenAssignRest E kPtr ksBT ⋆ R))))))))))) =
      (array (t := i32) kPtr (kittenHdrWords ksBT) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ksBT.lvlArr ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ksBT.rsn ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ksBT.trl ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ksBT.flags ⋆
                (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ksBT.vals ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ksBT.clOff ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ksBT.clSz ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ksBT.units ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ksBT.arena ⋆
                          (kittenAssignRest E kPtr ksBT ⋆ R))))))))))) := by
    congr 1; exact k1_asgn_learn_perm.symm
  exact heq ▸ hm

private def k1AsgnUnitsRest (E : KittenSub) (kPtr : BitVec 64) (ks ksBT : KittenState)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ksBT.lvlArr ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
          (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ksBT.vals ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ksBT.clOff ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ksBT.clSz ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ksBT.arena ⋆
                  (kittenAssignRest E kPtr ksBT ⋆ R))))))))

private theorem k1_asgn_mem_to_units {E : KittenSub} {kPtr : BitVec 64} {ks ksBT : KittenState}
    {R : Mem 64 → Prop} {m : Mem 64} (hrsn : ksBT.rsn = ks.rsn)
    (htrl : ksBT.trl = ks.trl) (hfl : ksBT.flags = ks.flags)
    (hm : (kittenMem E kPtr ksBT ⋆ R) m) :
    (array (t := i32) kPtr (kittenHdrWords ksBT) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ksBT.units ⋆
        k1AsgnUnitsRest E kPtr ks ksBT R)) m := by
  simp only [kittenMem_eq_assign, sep_assoc] at hm
  rw [hrsn, htrl, hfl] at hm
  dsimp only [k1AsgnUnitsRest]
  have heq :
      (array (t := i32) kPtr (kittenHdrWords ksBT) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ksBT.lvlArr ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ksBT.vals ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ksBT.clOff ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ksBT.clSz ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ksBT.units ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ksBT.arena ⋆
                          (kittenAssignRest E kPtr ksBT ⋆ R))))))))))) =
      (array (t := i32) kPtr (kittenHdrWords ksBT) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ksBT.units ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ksBT.lvlArr ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                  (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ksBT.vals ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ksBT.clOff ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ksBT.clSz ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ksBT.arena ⋆
                          (kittenAssignRest E kPtr ksBT ⋆ R))))))))))) := by
    congr 1; exact k1_asgn_p7
  exact heq ▸ hm

private theorem k1_asgn_units_to_mid {E : KittenSub} {kPtr : BitVec 64}
    {ks ksBT ksL : KittenState} {units' : List (BitVec 32)}
    {lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)} {R : Mem 64 → Prop} {m : Mem 64}
    (hlvl : ksBT.lvlArr = lvl0) (hvals : ksBT.vals = vals0)
    (hco : ksBT.clOff = ksL.clOff) (hcs : ksBT.clSz = ksL.clSz)
    (hun : units' = ksL.units) (har : ksBT.arena = ksL.arena)
    (hrest : kittenAssignRest E kPtr ksBT = kittenAssignRest E kPtr ks)
    (hm : (array (t := i32) kPtr (kittenHdrWords ksL) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) units' ⋆
        k1AsgnUnitsRest E kPtr ks ksBT R)) m) :
    (array (t := i32) kPtr (kittenHdrWords ksL) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
              (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                k1AsgnTailMem E kPtr ks ksL R)))))) m := by
  dsimp only [k1AsgnUnitsRest] at hm
  dsimp only [k1AsgnTailMem]
  rw [← hlvl, ← hvals, ← hun, ← hco, ← hcs, ← har, ← hrest]
  have heq :
      (array (t := i32) kPtr (kittenHdrWords ksL) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) units' ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ksBT.lvlArr ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                  (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ksBT.vals ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ksBT.clOff ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ksBT.clSz ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ksBT.arena ⋆
                          (kittenAssignRest E kPtr ksBT ⋆ R))))))))))) =
      (array (t := i32) kPtr (kittenHdrWords ksL) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ksBT.lvlArr ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ksBT.vals ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ksBT.clOff ⋆
                    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ksBT.clSz ⋆
                      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) units' ⋆
                        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ksBT.arena ⋆
                          (kittenAssignRest E kPtr ksBT ⋆ R))))))))))) := by
    congr 1; exact k1_asgn_p7.symm
  exact heq ▸ hm

private theorem k1_asgn_mid_of_learn {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {lit rsn tk' : BitVec 32} {nant : Nat}
    {ar' units' hdrT' : List (BitVec 32)}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hsync : KittenTrailSynced ks)
    (hmv : ks.max_v = E.mv32) (hlit : lit.toNat < 2 * ks.nv.toNat)
    (hk0 : ks.lvl = 0#32) (hrsn_ne : rsn ≠ 0xFFFFFFFF#32)
    (hrsn : rsn.toNat < ks.nc.toNat)
    (hrsn_lits : ∀ x ∈ kittenClauseLits ks rsn.toNat, x = lit.toNat ∨ ks.vals[x]? = some 2#8)
    (hrsn_mem : lit.toNat ∈ kittenClauseLits ks rsn.toNat)
    (hnc_lt : ks.nc.toNat < E.maxCl) (hnant_le : nant ≤ 0xFFFF)
    (hal_lt : ks.alen.toNat + nant < E.acap)
    (har_len : ar'.length = E.acap)
    (har_pre : ∀ i < ks.alen.toNat, ar'[i]? = ks.arena[i]?)
    (har_ant : ∀ j < nant, (ar'[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat)
    (har_lit : ar'[ks.alen.toNat + nant]? = some lit)
    (hunits_len : units'.length = E.effV)
    (hhdrT_len : hdrT'.length = 7)
    (hhdrT_other : ∀ i < 7, i ≠ 4 → hdrT'[i]? = ks.hdrTail[i]?)
    (hnu_case :
      ((ks.hdrTail[4]?.getD 0#32).toNat < E.effV ∧
        units' = ks.units.set (ks.hdrTail[4]?.getD 0#32).toNat ks.nc ∧
        hdrT' = ks.hdrTail.set 4 (ks.hdrTail[4]?.getD 0#32 + 1#32)) ∨
      (¬ (ks.hdrTail[4]?.getD 0#32).toNat < E.effV ∧
        units' = ks.units ∧ hdrT' = ks.hdrTail)) :
    let enc_na : BitVec 32 := BitVec.ofNat 32 nant
    let ksL : KittenState :=
      { ks with
        nc := ks.nc + 1#32
        alen := BitVec.ofNat 32 (ks.alen.toNat + nant + 1)
        ticks := tk'
        hdrTail := hdrT'
        clOff := ks.clOff.set ks.nc.toNat (BitVec.ofNat 32 (ks.alen.toNat + nant))
        clSz := ks.clSz.set ks.nc.toNat (1#32 ||| 0x4000#32 ||| (enc_na <<< 16))
        units := units'
        arena := ar' }
    K1AsgnMidOk E P kPtr ks ksL lit rsn ks.nc := by
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hmc_b := kittenSub_maxCl_bounds hE
  have hac_b := kittenSub_acap_bounds hE
  have hcsz_b := k1_asgn_csz_bits nant hnant_le
  obtain ⟨hinvL, hsyncL, htailL, hentL⟩ := k1_asgn_learn_inv hE hinv hsync hmv hlit hk0 hrsn
    hrsn_lits hrsn_mem hnc_lt hnant_le hal_lt har_len har_pre har_ant har_lit
    hunits_len hhdrT_len hhdrT_other hnu_case
  have hnc_lt32 : ks.nc.toNat + 1 < 2 ^ 32 := by have := hcl.nc_le; omega
  have hal_lt32 : ks.alen.toNat + nant + 1 < 2 ^ 32 := by
    unfold LeanQbe.T.Examples.Kissat.Ref.dimacsBound at hac_b; omega
  refine
    { nv_eq := rfl, lvl_eq := rfl, prop_eq := rfl, te_eq := rfl, un_eq := rfl,
      inc_eq := rfl, na_eq := rfl, ass_eq := rfl, st_eq := rfl, neq_eq := rfl,
      mv_eq := rfl, mc_eq := rfl, lvlA_eq := rfl, rsnA_eq := rfl, trlA_eq := rfl,
      flA_eq := rfl, valsA_eq := rfl, rest_eq := rfl,
      nc_ge := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnc_lt32]; omega
      al_ge := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hal_lt32]; omega
      inv := hinvL, sync := hsyncL, tail := htailL,
      lvl0_ent := fun _ => hentL
      dec := fun hk_pos => False.elim (by rw [hk0] at hk_pos; revert hk_pos; decide)
      rsn_ok := Or.inr ?_
      non_lvl0 := fun h => h.elim (fun hk_ne => absurd hk0 hk_ne) (fun hr => absurd hr hrsn_ne)
      prop_pres := ⟨rfl,
        by rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnc_lt32]; omega,
        rfl, rfl,
        by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hal_lt32]; omega,
        fun hk_ne => absurd hk0 hk_ne, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      whead_eq := rfl, wnext_eq := rfl, wblit_eq := rfl, wtail_eq := rfl
      rsn_ne := fun _ h => by
        rw [h] at hnc_lt
        have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 2 ^ 32 - 1 := by decide
        omega
      clOff_old := fun c hc => List.getElem?_set_ne (by omega)
      clSz_old := fun c hc => List.getElem?_set_ne (by omega)
      arena_old := har_pre
      nunits_ge := by
        rcases hnu_case with ⟨hnu_lt, _, rfl⟩ | ⟨_, _, rfl⟩
        · have h4 : 4 < ks.hdrTail.length := by rw [hsh.hdrTail_len]; decide
          rw [List.getElem?_set_self h4, Option.getD_some]
          have hmE := (kittenSub_effV_bounds hE).2.1; bv_omega
        · exact Nat.le_refl _ }
  have hncL : (ks.nc + 1#32).toNat = ks.nc.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnc_lt32]
  have hoff_new :
      ((ks.clOff.set ks.nc.toNat (BitVec.ofNat 32 (ks.alen.toNat + nant)))[ks.nc.toNat]?.getD
        0#32).toNat = ks.alen.toNat + nant := by
    rw [List.getElem?_set_self (by rw [hsh.clOff_len]; exact hnc_lt), Option.getD_some,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsz_new :
      ((ks.clSz.set ks.nc.toNat
        (1#32 ||| 0x4000#32 ||| (BitVec.ofNat 32 nant <<< 16)))[ks.nc.toNat]?.getD 0#32 &&&
        0x3FFF#32).toNat = 1 := by
    rw [List.getElem?_set_self (by rw [hsh.clSz_len]; exact hnc_lt), Option.getD_some,
      hcsz_b.1]
    rfl
  have hlits_new : kittenClauseLits
      { ks with
        nc := ks.nc + 1#32, alen := BitVec.ofNat 32 (ks.alen.toNat + nant + 1), ticks := tk',
        hdrTail := hdrT',
        clOff := ks.clOff.set ks.nc.toNat (BitVec.ofNat 32 (ks.alen.toNat + nant)),
        clSz := ks.clSz.set ks.nc.toNat (1#32 ||| 0x4000#32 ||| (BitVec.ofNat 32 nant <<< 16)),
        units := units', arena := ar' } ks.nc.toNat = [lit.toNat] := by
    unfold kittenClauseLits kittenClauseOff kittenClauseSize
    change ((ar'.drop _).take _).map BitVec.toNat = [lit.toNat]
    rw [hoff_new, hsz_new]
    have htake : (ar'.drop (ks.alen.toNat + nant)).take 1 = [lit] := by
      apply List.ext_getElem?; intro j
      rcases j with _ | j
      · simp [har_lit]
      · simp only [List.getElem?_take]; split <;> simp_all
    rw [htake]; rfl
  refine ⟨by rw [hncL]; omega, ?_, fun x hx hne => ?_⟩
  · change lit.toNat ∈ kittenClauseLits _ ks.nc.toNat; rw [hlits_new]; simp
  · change x ∈ kittenClauseLits _ ks.nc.toNat at hx
    rw [hlits_new, List.mem_singleton] at hx; exact absurd hx hne

private def K1AsgnWhileInv (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (lvl0 : List (BitVec 32)) (vals0 : List (BitVec 8)) (R : Mem 64 → Prop)
    (roff rsz lit : BitVec 32) (st : BitVec 32 × BitVec 32 × List (BitVec 32))
    (m : Mem 64) : Prop :=
  let nant := st.1; let ri := st.2.1; let ar := st.2.2
  ri.toNat ≤ rsz.toNat ∧
  1 ≤ nant.toNat ∧ nant.toNat ≤ 1 + ri.toNat ∧
  ((∃ k < ri.toNat, ks.arena[roff.toNat + k]?.getD 0#32 = lit) → nant.toNat ≤ ri.toNat) ∧
  ar.length = E.acap ∧
  (∀ j < ks.alen.toNat, ar[j]? = ks.arena[j]?) ∧
  (∀ j < nant.toNat, (ar[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat) ∧
  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
    (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ar ⋆
      k1AsgnWhileRest E kPtr ks lvl0 vals0 R)) m

private theorem k1_asgn_hdr_set13_1 (ks : KittenState) (al' nc' : BitVec 32) :
    ((kittenHdrWords ks).set 13 al').set 1 nc' =
      kittenHdrWords { ks with nc := nc', alen := al' } := rfl

private theorem k1_asgn_hdr_set29 (ks : KittenState) (nu' : BitVec 32) :
    (kittenHdrWords ks).set 29 nu' =
      kittenHdrWords { ks with hdrTail := ks.hdrTail.set 4 nu' } := by
  unfold kittenHdrWords; rfl

private theorem k1_asgn_after_ticks_wp {Γ : Env} {Q : Post []} {X : XPost}
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {lit rsn tk' : BitVec 32} {nant : BitVec 32}
    {lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)}
    {arFin clOff' clSz' : List (BitVec 32)}
    {R : Mem 64 → Prop} {m8 : Mem 64}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hsync : KittenTrailSynced ks)
    (hmv : ks.max_v = E.mv32) (hlit : lit.toNat < 2 * ks.nv.toNat)
    (hk0 : ks.lvl = 0#32) (hrsn_ne : rsn ≠ 0xFFFFFFFF#32)
    (hrsn_nc : rsn.toNat < ks.nc.toNat)
    (hrsn_lits : ∀ x ∈ kittenClauseLits ks rsn.toNat, x = lit.toNat ∨ ks.vals[x]? = some 2#8)
    (hrsn_mem : lit.toNat ∈ kittenClauseLits ks rsn.toNat)
    (hnc_lt : ks.nc.toNat < E.maxCl) (hna_le16k : nant.toNat ≤ 0xFFFF)
    (hal_na_lt : ks.alen.toNat + nant.toNat < E.acap)
    (harFin_len : arFin.length = E.acap)
    (harFin_pre : ∀ i < ks.alen.toNat, arFin[i]? = ks.arena[i]?)
    (harFin_ant : ∀ j < nant.toNat, (arFin[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat)
    (harFin_lit : arFin[ks.alen.toNat + nant.toNat]? = some lit)
    (hclOff_def : clOff' = ks.clOff.set ks.nc.toNat (BitVec.ofNat 32 (ks.alen.toNat + nant.toNat)))
    (hclSz_def : clSz' =
      ks.clSz.set ks.nc.toNat (1#32 ||| 0x4000#32 ||| (BitVec.ofNat 32 nant.toNat <<< 16)))
    (hm8_u : (array (t := i32) kPtr (kittenHdrWords
      { ks with nc := ks.nc + 1#32, alen := BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1),
                ticks := tk', lvlArr := lvl0, vals := vals0,
                clOff := clOff', clSz := clSz', arena := arFin }) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) ks.units ⋆
        k1AsgnUnitsRest E kPtr ks
          { ks with nc := ks.nc + 1#32, alen := BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1),
                    ticks := tk', lvlArr := lvl0, vals := vals0,
                    clOff := clOff', clSz := clSz', arena := arFin } R)) m8)
    {J2 : Cont [i32]}
    (hJ2 : ∀ ksL m', ksL.max_v = E.mv32 → K1AsgnMidOk E P kPtr ks ksL lit rsn ks.nc →
      (array (t := i32) kPtr (kittenHdrWords ksL) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                  k1AsgnTailMem E kPtr ks ksL R)))))) m' →
      J2 (ks.nc, ()) m') :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var E.mc32, ()) }
        fun p_121 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_121.fst, Arg.imm 4, ()) } fun p_122 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p_122.fst, ()) }
        fun p_123 =>
      Expr.let_
        { sig := [i32, i32], code := OpCode.shl i32,
          args := (Arg.var E.mv32, Arg.imm 1, ()) } fun p_124 =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_124.fst, ()) }
        fun p_125 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_125.fst, Arg.imm 4, ()) } fun p_126 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var p_123.fst, Arg.var p_126.fst, ()) } fun p_127 =>
      Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 29, ()) } fun p_128 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.mul i64,
          args := (Arg.var p_128.fst, Arg.imm 4, ()) } fun p_129 =>
      Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var kPtr, Arg.var p_129.fst, ()) } fun p_130 =>
      Expr.load i32 (Arg.var p_130.fst) fun ld_9 =>
      Expr.group (sig := [[]])
        (fun _Js_3 => Blocks.cons (fun _p => Expr.jump J2 (Arg.var ks.nc, ())) Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
            args := (Arg.var ld_9, Arg.var E.mv32, ()) } fun p_131 =>
        Expr.jnz (Arg.var p_131.fst)
          (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_9, ()) }
            fun p_132 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.mul i64,
              args := (Arg.var p_132.fst, Arg.imm 4, ()) } fun p_133 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var p_127.fst, Arg.var p_133.fst, ()) } fun p_134 =>
          Expr.store (Arg.var (t := i32) ks.nc) (Arg.var p_134.fst)
            (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 29, ()) }
              fun p_135 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_135.fst, Arg.imm 4, ()) } fun p_136 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var kPtr, Arg.var p_136.fst, ()) } fun p =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.add i32,
                args := (Arg.var ld_9, Arg.imm 1, ()) } fun p_137 =>
            Expr.store (Arg.var p_137.fst) (Arg.var p.fst) (Expr.jump Js.fst ())))
          (Expr.jump Js.fst ()))
      m8 := by
  have hev := kittenSub_effV_bounds hE
  have hsh := kittenInv_shapes_at hE hinv hmv
  have h4b : i32.bytes = 4 := rfl
  obtain ⟨ksT, hksT_def⟩ : ∃ ksT : KittenState, ksT =
      { ks with nc := ks.nc + 1#32, alen := BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1),
                ticks := tk', lvlArr := lvl0, vals := vals0,
                clOff := clOff', clSz := clSz', arena := arFin } := ⟨_, rfl⟩
  rw [← hksT_def] at hm8_u
  have hkhT : (kittenHdrWords ksT).length = 32 := by
    rw [hksT_def]; exact kittenHdrWords_length hsh.hdrTail_len
  have h29 : (kittenHdrWords ksT)[29]'(by omega) = ks.hdrTail[4]?.getD 0#32 := by
    have ht : 4 < ks.hdrTail.length := by rw [hsh.hdrTail_len]; omega
    change ksT.hdrTail[4]'(by rw [hksT_def]; exact ht) = ks.hdrTail[4]?.getD 0#32
    simp only [hksT_def, List.getElem?_eq_getElem ht, Option.getD_some]
  have hptr_h29 : (Arg.var (t := i64) (kPtr + 29#64 * 4#64)).val =
      kPtr + BitVec.ofNat 64 (i32.bytes * 29) := rfl
  c0_let_simp
  refine wp_load_array (by decide) hptr_h29 (by omega) hm8_u ?_
  rw [h29]
  refine wp_join0 (fun m' => ∃ ksL : KittenState,
      ksL.max_v = E.mv32 ∧ K1AsgnMidOk E P kPtr ks ksL lit rsn ks.nc ∧
      (array (t := i32) kPtr (kittenHdrWords ksL) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                  k1AsgnTailMem E kPtr ks ksL R)))))) m')
    (fun _ m' ⟨ksL, hmvL, hmidL, hm'⟩ => by
      rw [Blocks.get_here]; exact hJ2 ksL m' hmvL hmidL hm')
    (fun J_nu hJ_nu => ?_)
  c0_hfast_nogrp
  · have hnu_lt : (ks.hdrTail[4]?.getD 0#32).toNat < E.mv32.toNat := ‹_›
    have hnu_mv : (ks.hdrTail[4]?.getD 0#32).toNat < E.effV := by
      rwa [kittenSub_mv32_toNat hE] at hnu_lt
    have hnu_u_len : (ks.hdrTail[4]?.getD 0#32).toNat < ks.units.length := by
      rw [hsh.units_len]; exact hnu_mv
    have hptr_u_nu :
        (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oClSz) +
          BitVec.setWidth 64 E.mc32 * 4#64 +
          BitVec.setWidth 64 (E.mv32 <<< 1) * 4#64 +
          BitVec.setWidth 64 (ks.hdrTail[4]?.getD 0#32) * 4#64)).val =
        (kPtr + BitVec.ofNat 64 (4 * E.oUnits)) +
          BitVec.ofNat 64 (i32.bytes * (ks.hdrTail[4]?.getD 0#32).toNat) := by
      have hnu_eq : BitVec.setWidth 64 (ks.hdrTail[4]?.getD 0#32) * 4 =
          BitVec.ofNat 64 (i32.bytes * (ks.hdrTail[4]?.getD 0#32).toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [h4b]; have := hev.2.1
        simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      dsimp only [Arg.val]
      rw [show (4#64 : BitVec 64) = 4 from rfl, k1_ptr_units_step kPtr hE, hnu_eq]
    rw [k1_asgn_p1] at hm8_u
    refine wp_store_array (by decide) hptr_u_nu hnu_u_len hm8_u fun m9 hm9_u => ?_
    rw [k1_asgn_p1] at hm9_u
    dsimp only [Arg.val] at hm9_u
    c0_let_simp
    refine wp_store_array (by decide) hptr_h29 (by omega) hm9_u fun m10 hm10_u => ?_
    dsimp only [Arg.val] at hm10_u
    obtain ⟨units', hunits'_def⟩ : ∃ u, u = ks.units.set (ks.hdrTail[4]?.getD 0#32).toNat ks.nc :=
      ⟨_, rfl⟩
    obtain ⟨hdrT', hhdrT'_def⟩ : ∃ h, h = ks.hdrTail.set 4 (ks.hdrTail[4]?.getD 0#32 + 1#32) :=
      ⟨_, rfl⟩
    obtain ⟨ksL, hksL_def⟩ : ∃ ksL : KittenState, ksL =
        { ks with
          nc := ks.nc + 1#32
          alen := BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1)
          ticks := tk'
          hdrTail := hdrT'
          clOff := ks.clOff.set ks.nc.toNat (BitVec.ofNat 32 (ks.alen.toNat + nant.toNat))
          clSz := ks.clSz.set ks.nc.toNat
            (1#32 ||| 0x4000#32 ||| (BitVec.ofNat 32 nant.toNat <<< 16))
          units := units'
          arena := arFin } := ⟨_, rfl⟩
    have hhdr_u : (kittenHdrWords ksT).set 29 (ks.hdrTail[4]?.getD 0#32 + 1) =
        kittenHdrWords ksL := by
      rw [hksT_def, k1_asgn_hdr_set29, show (1 : BitVec 32) = 1#32 from rfl, ← hhdrT'_def,
        hksL_def]
      rfl
    rw [hhdr_u, ← hunits'_def] at hm10_u
    have hm10_mid := k1_asgn_units_to_mid
      (by rw [hksT_def]) (by rw [hksT_def])
      (by rw [hksT_def, hksL_def, hclOff_def])
      (by rw [hksT_def, hksL_def, hclSz_def])
      (by rw [hksL_def]) (by rw [hksT_def, hksL_def])
      (by rw [hksT_def]; rfl) hm10_u
    have hmidL_raw := k1_asgn_mid_of_learn (kPtr := kPtr) (tk' := tk') hE hinv hsync hmv hlit hk0
      hrsn_ne hrsn_nc hrsn_lits hrsn_mem hnc_lt hna_le16k hal_na_lt
      harFin_len harFin_pre harFin_ant harFin_lit
      (by rw [hunits'_def, List.length_set, hsh.units_len])
      (by rw [hhdrT'_def, List.length_set, hsh.hdrTail_len])
      (fun i hi hne => by rw [hhdrT'_def, List.getElem?_set_ne hne.symm])
      (Or.inl ⟨hnu_mv, hunits'_def, hhdrT'_def⟩)
    have hmidL : K1AsgnMidOk E P kPtr ks ksL lit rsn ks.nc := by rw [hksL_def]; exact hmidL_raw
    have hmvL : ksL.max_v = E.mv32 := by rw [hksL_def]; exact hmv
    exact hJ_nu m10 ⟨ksL, hmvL, hmidL, hm10_mid⟩
  · have hnu_nlt : ¬ (ks.hdrTail[4]?.getD 0#32).toNat < E.mv32.toNat := ‹_›
    have hnu_nmv : ¬ (ks.hdrTail[4]?.getD 0#32).toNat < E.effV := by
      rwa [← kittenSub_mv32_toNat hE]
    obtain ⟨ksL, hksL_def⟩ : ∃ ksL : KittenState, ksL =
        { ks with
          nc := ks.nc + 1#32
          alen := BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1)
          ticks := tk'
          hdrTail := ks.hdrTail
          clOff := ks.clOff.set ks.nc.toNat (BitVec.ofNat 32 (ks.alen.toNat + nant.toNat))
          clSz := ks.clSz.set ks.nc.toNat
            (1#32 ||| 0x4000#32 ||| (BitVec.ofNat 32 nant.toNat <<< 16))
          units := ks.units
          arena := arFin } := ⟨_, rfl⟩
    have hhdr_u : kittenHdrWords ksT = kittenHdrWords ksL := by
      rw [hksT_def, hksL_def]; rfl
    rw [hhdr_u] at hm8_u
    have hm8_mid := k1_asgn_units_to_mid
      (by rw [hksT_def]) (by rw [hksT_def])
      (by rw [hksT_def, hksL_def, hclOff_def])
      (by rw [hksT_def, hksL_def, hclSz_def])
      (by rw [hksL_def]) (by rw [hksT_def, hksL_def])
      (by rw [hksT_def]; rfl) hm8_u
    have hmidL_raw := k1_asgn_mid_of_learn (kPtr := kPtr) (tk' := tk') hE hinv hsync hmv hlit hk0
      hrsn_ne hrsn_nc hrsn_lits hrsn_mem hnc_lt hna_le16k hal_na_lt
      harFin_len harFin_pre harFin_ant harFin_lit
      hsh.units_len hsh.hdrTail_len (fun _ _ _ => rfl)
      (Or.inr ⟨hnu_nmv, rfl, rfl⟩)
    have hmidL : K1AsgnMidOk E P kPtr ks ksL lit rsn ks.nc := by rw [hksL_def]; exact hmidL_raw
    have hmvL : ksL.max_v = E.mv32 := by rw [hksL_def]; exact hmv
    exact hJ_nu m8 ⟨ksL, hmvL, hmidL, hm8_mid⟩

private theorem k1_asgn_post_while_wp {Γ : Env} {Q : Post []} {X : XPost}
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec)
    {E : KittenSub} {P : (Nat → Bool) → Prop} {kPtr : BitVec 64}
    {ks : KittenState} {lit rsn nant : BitVec 32} {rsz : BitVec 32}
    {lvl0 : List (BitVec 32)} {vals0 : List (BitVec 8)} {arFin : List (BitVec 32)}
    {R : Mem 64 → Prop} {m3 : Mem 64}
    (hE : E.Valid) (hinv : KittenInv E.cap P ks) (hsync : KittenTrailSynced ks)
    (hmv : ks.max_v = E.mv32) (hlit : lit.toNat < 2 * ks.nv.toNat)
    (hk0 : ks.lvl = 0#32) (hrsn_ne : rsn ≠ 0xFFFFFFFF#32)
    (hrsn_nc : rsn.toNat < ks.nc.toNat)
    (hrsn_lits : ∀ x ∈ kittenClauseLits ks rsn.toNat, x = lit.toNat ∨ ks.vals[x]? = some 2#8)
    (hrsn_mem : lit.toNat ∈ kittenClauseLits ks rsn.toNat)
    (hlvl0_eq : lvl0 = ks.lvlArr.set (lit >>> 1).toNat ks.lvl)
    (hvals0_eq : vals0 = (ks.vals.set lit.toNat 1#8).set (lit ^^^ 1#32).toNat 2#8)
    (hnc_lt : ks.nc.toNat < E.maxCl) (hrsz_le16k : rsz.toNat ≤ 0x3FFF)
    (hna_le_rsz : nant.toNat ≤ rsz.toNat) (hal_na_lt : ks.alen.toNat + nant.toNat < E.acap)
    (harFin_len : arFin.length = E.acap)
    (harFin_pre : ∀ i < ks.alen.toNat, arFin[i]? = ks.arena[i]?)
    (harFin_ant : ∀ j < nant.toNat, (arFin[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat)
    (harFin_lit : arFin[ks.alen.toNat + nant.toNat]? = some lit)
    (hm3_l : (array (t := i32) kPtr (kittenHdrWords ks) ⋆
      (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ks.clOff ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ks.clSz ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) arFin ⋆
            k1AsgnLearnRest E kPtr ks lvl0 vals0 R)))) m3)
    {J2 : Cont [i32]}
    (hJ2 : ∀ ksL m', ksL.max_v = E.mv32 → K1AsgnMidOk E P kPtr ks ksL lit rsn ks.nc →
      (array (t := i32) kPtr (kittenHdrWords ksL) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                  k1AsgnTailMem E kPtr ks ksL R)))))) m' →
      J2 (ks.nc, ()) m') :
    wp Γ Q X
      (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ks.nc, ()) }
        fun p_100 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.mul i64, args := (Arg.var p_100.fst, Arg.imm 4, ()) }
          fun p_101 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClOff)), Arg.var p_101.fst, ()) }
          fun p_102 =>
        Expr.let_
          { sig := [i32, i32], code := OpCode.add i32, args := (Arg.var ks.alen, Arg.var nant, ()) }
          fun p_103 =>
        Expr.store (Arg.var p_103.fst) (Arg.var p_102.fst)
          (Expr.group (sig := [[i32]])
            (fun _Js_2 => Blocks.cons (fun p_104 =>
              Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ks.nc, ()) }
                fun p_105 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.mul i64,
                  args := (Arg.var p_105.fst, Arg.imm 4, ()) } fun p_106 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args :=
                    (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p_106.fst, ()) }
                fun p_107 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.or i32, args := (Arg.imm 1, Arg.imm 16384, ()) }
                fun p_108 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.shl i32,
                  args := (Arg.var p_104.fst, Arg.imm 16, ()) } fun p_109 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.or i32,
                  args := (Arg.var p_108.fst, Arg.var p_109.fst, ()) } fun p_110 =>
              Expr.store (Arg.var p_110.fst) (Arg.var p_107.fst)
                (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 13, ()) }
                  fun p_111 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_111.fst, Arg.imm 4, ()) } fun p_112 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var kPtr, Arg.var p_112.fst, ()) } fun p_113 =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var ks.alen, Arg.var nant, ()) } fun p_114 =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.add i32,
                    args := (Arg.var p_114.fst, Arg.imm 1, ()) } fun p_115 =>
                Expr.store (Arg.var p_115.fst) (Arg.var p_113.fst)
                  (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 1, ()) }
                    fun p_116 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.var p_116.fst, Arg.imm 4, ()) } fun p_117 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var kPtr, Arg.var p_117.fst, ()) } fun p_118 =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.add i32,
                      args := (Arg.var ks.nc, Arg.imm 1, ()) } fun p_119 =>
                  Expr.store (Arg.var p_119.fst) (Arg.var p_118.fst)
                    (Expr.call (as := [i64, i64]) (bs := []) "kitten_add_ticks"
                      (Arg.var kPtr, Arg.imm 1, ()) fun _p_120 =>
                    Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var E.mc32, ()) }
                      fun p_121 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_121.fst, Arg.imm 4, ()) } fun p_122 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args :=
                          (Arg.var (kPtr + BitVec.ofNat 64 (4 * E.oClSz)), Arg.var p_122.fst, ()) }
                      fun p_123 =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.shl i32,
                        args := (Arg.var E.mv32, Arg.imm 1, ()) } fun p_124 =>
                    Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_124.fst, ()) }
                      fun p_125 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_125.fst, Arg.imm 4, ()) } fun p_126 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p_123.fst, Arg.var p_126.fst, ()) } fun p_127 =>
                    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 29, ()) }
                      fun p_128 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.mul i64,
                        args := (Arg.var p_128.fst, Arg.imm 4, ()) } fun p_129 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var kPtr, Arg.var p_129.fst, ()) } fun p_130 =>
                    Expr.load i32 (Arg.var p_130.fst) fun ld_9 =>
                    Expr.group (sig := [[]])
                      (fun _Js_3 =>
                        Blocks.cons (fun _p => Expr.jump J2 (Arg.var ks.nc, ())) Blocks.nil)
                      fun Js =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.cmp CmpOp.ult i32 Ty.bool rfl,
                          args := (Arg.var ld_9, Arg.var E.mv32, ()) } fun p_131 =>
                      Expr.jnz (Arg.var p_131.fst)
                        (Expr.let_
                          { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld_9, ()) }
                          fun p_132 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p_132.fst, Arg.imm 4, ()) } fun p_133 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.add i64,
                            args := (Arg.var p_127.fst, Arg.var p_133.fst, ()) } fun p_134 =>
                        Expr.store (Arg.var (t := i32) ks.nc) (Arg.var p_134.fst)
                          (Expr.let_
                            { sig := [i32], code := OpCode.zext 32 64, args := (Arg.imm 29, ()) }
                            fun p_135 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.mul i64,
                              args := (Arg.var p_135.fst, Arg.imm 4, ()) } fun p_136 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var kPtr, Arg.var p_136.fst, ()) } fun p =>
                          Expr.let_
                            { sig := [i32, i32], code := OpCode.add i32,
                              args := (Arg.var ld_9, Arg.imm 1, ()) } fun p_137 =>
                          Expr.store (Arg.var p_137.fst) (Arg.var p.fst) (Expr.jump Js.fst ())))
                        (Expr.jump Js.fst ()))))) Blocks.nil)
            fun Js =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp CmpOp.ugt i32 Ty.bool rfl,
                args := (Arg.var nant, Arg.imm 65535, ()) } fun p =>
            Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 65535, ()))
              (Expr.jump Js.fst (Arg.var nant, ()))))
      m3 := by
  have hac_b := kittenSub_acap_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hev := kittenSub_effV_bounds hE
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have h4b : i32.bytes = 4 := rfl
  have hna_le16k : nant.toNat ≤ 0xFFFF := by omega
  have hnc_co_len : ks.nc.toNat < ks.clOff.length := by rw [hsh.clOff_len]; omega
  have hptr_co_nc :
      (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oClOff) +
        BitVec.setWidth 64 ks.nc * 4#64)).val =
      (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) +
        BitVec.ofNat 64 (i32.bytes * ks.nc.toNat) := by
    simp only [Arg.val, h4b]
    congr 1; apply BitVec.eq_of_toNat_eq
    have := hmc_b
    simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  c0_let_simp
  rw [k1_asgn_p1] at hm3_l
  refine wp_store_array (by decide) hptr_co_nc hnc_co_len hm3_l fun m4 hm4_l => ?_
  rw [k1_asgn_p1] at hm4_l
  dsimp only [Arg.val] at hm4_l
  obtain ⟨clOff', hclOff'_def⟩ : ∃ x, x = ks.clOff.set ks.nc.toNat
      (BitVec.ofNat 32 (ks.alen.toNat + nant.toNat)) := ⟨_, rfl⟩
  have hclOff_eq_bv : ks.alen + nant = BitVec.ofNat 32 (ks.alen.toNat + nant.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have := hcl.alen_le; unfold Ref.dimacsBound at hac_b
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hclOff_eq' : ks.clOff.set ks.nc.toNat (ks.alen + nant) = clOff' := by
    rw [hclOff'_def, hclOff_eq_bv]
  rw [hclOff_eq'] at hm4_l
  refine k1_wp_val_group (nant, ()) ?_ ?_
  · intro _
    rw [Blocks.get_here]
    c0_let_simp
    have hnc_csz_len : ks.nc.toNat < ks.clSz.length := by rw [hsh.clSz_len]; omega
    have hptr_csz_nc :
        (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oClSz) +
          BitVec.setWidth 64 ks.nc * 4#64)).val =
        (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) +
          BitVec.ofNat 64 (i32.bytes * ks.nc.toNat) := by
      simp only [Arg.val, h4b]
      congr 1; apply BitVec.eq_of_toNat_eq
      have := hmc_b
      simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    rw [k1_asgn_p1 (X := array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) clOff'),
      k1_asgn_p1] at hm4_l
    refine wp_store_array (by decide) hptr_csz_nc hnc_csz_len hm4_l fun m5 hm5_l => ?_
    rw [← k1_asgn_p1,
      ← k1_asgn_p1 (X := array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) clOff')] at hm5_l
    dsimp only [Arg.val] at hm5_l
    have hcsz_eq_bv : ((1 : BitVec 32) ||| (16384 : BitVec 32) ||| nant <<< 16) =
        (1#32 ||| 0x4000#32 ||| (BitVec.ofNat 32 nant.toNat <<< 16)) := by
      simp [BitVec.ofNat_toNat]
    obtain ⟨clSz', hclSz'_def⟩ : ∃ x, x = ks.clSz.set ks.nc.toNat
        (1#32 ||| 0x4000#32 ||| (BitVec.ofNat 32 nant.toNat <<< 16)) := ⟨_, rfl⟩
    have hclSz_eq' :
        ks.clSz.set ks.nc.toNat ((1 : BitVec 32) ||| (16384 : BitVec 32) ||| nant <<< 16) =
        clSz' := by
      rw [hclSz'_def, hcsz_eq_bv]
    rw [hclSz_eq'] at hm5_l
    c0_let_simp
    have hptr_h13 : (Arg.var (t := i64) (kPtr + 13#64 * 4#64)).val =
        kPtr + BitVec.ofNat 64 (i32.bytes * 13) := rfl
    have hptr_h1 : (Arg.var (t := i64) (kPtr + 1#64 * 4#64)).val =
        kPtr + BitVec.ofNat 64 (i32.bytes * 1) := rfl
    refine wp_store_array (by decide) hptr_h13 (by omega) hm5_l fun m6 hm6_l => ?_
    dsimp only [Arg.val] at hm6_l
    c0_let_simp
    refine wp_store_array (by decide) hptr_h1 (by simp [hkh]) hm6_l fun m7 hm7_l => ?_
    dsimp only [Arg.val] at hm7_l
    obtain ⟨ksBT, hksBT_def⟩ : ∃ ksBT : KittenState, ksBT =
        { ks with
          nc := ks.nc + 1#32
          alen := BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1)
          lvlArr := lvl0
          vals := vals0
          clOff := clOff'
          clSz := clSz'
          arena := arFin } := ⟨_, rfl⟩
    have hal1 : ks.alen + nant + (1 : BitVec 32) =
        BitVec.ofNat 32 (ks.alen.toNat + nant.toNat + 1) := by
      rw [hclOff_eq_bv]
      apply BitVec.eq_of_toNat_eq
      have := hcl.alen_le; unfold Ref.dimacsBound at hac_b
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hhdrBT :
        ((kittenHdrWords ks).set 13 (ks.alen + nant + (1 : BitVec 32))).set 1
          (ks.nc + (1 : BitVec 32)) = kittenHdrWords ksBT := by
      rw [hal1, k1_asgn_hdr_set13_1, show (1 : BitVec 32) = 1#32 from rfl, hksBT_def]
      rfl
    rw [hhdrBT] at hm7_l
    have hm7_l' : (array (t := i32) kPtr (kittenHdrWords ksBT) ⋆
        (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClOff)) ksBT.clOff ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oClSz)) ksBT.clSz ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oArena)) ksBT.arena ⋆
              k1AsgnLearnRest E kPtr ks lvl0 vals0 R)))) m7 := by
      rw [show ksBT.clOff = clOff' by rw [hksBT_def],
        show ksBT.clSz = clSz' by rw [hksBT_def],
        show ksBT.arena = arFin by rw [hksBT_def]]
      exact hm7_l
    have hm7_mem := k1_asgn_learn_to_mem (E := E) (kPtr := kPtr) (ks := ks) (ksBT := ksBT)
      (by rw [hksBT_def]) (by rw [hksBT_def]) (by rw [hksBT_def]) (by rw [hksBT_def])
      (by rw [hksBT_def]) (by rw [hksBT_def]) (by rw [hksBT_def]; rfl) hm7_l'
    clear hm7_l
    have hshBT : ksBT.ShapesOk E := by
      rw [hksBT_def]
      exact
        { hsh with
          lvlArr_len := by rw [hlvl0_eq]; simp [hsh.lvlArr_len]
          vals_len := by rw [hvals0_eq]; simp [hsh.vals_len]
          clOff_len := by rw [hclOff'_def, List.length_set, hsh.clOff_len]
          clSz_len := by rw [hclSz'_def, List.length_set, hsh.clSz_len]
          arena_len := harFin_len }
    refine wp_call_of_spec _ _ (hAddTicks (kPtr, 1#64, ()) _ _ _
      ⟨E, ksBT, R, hE, hshBT, hm7_mem, fun tk' m8 hm8_mem => ?_⟩)
    have hm8_u := k1_asgn_mem_to_units
      (by rw [hksBT_def]) (by rw [hksBT_def]) (by rw [hksBT_def]) hm8_mem
    clear hm8_mem
    rw [hksBT_def] at hm8_u
    exact k1_asgn_after_ticks_wp hE hinv hsync hmv hlit hk0 hrsn_ne hrsn_nc hrsn_lits hrsn_mem
      hnc_lt hna_le16k hal_na_lt harFin_len harFin_pre harFin_ant harFin_lit
      hclOff'_def hclSz'_def hm8_u hJ2
  · intro _ hJenc
    c0_hfast_nogrp
    · exact False.elim (by
        have hlt : BitVec.toNat 65535 < nant.toNat := ‹_›
        have h65 : (65535 : BitVec 32).toNat = 65535 := rfl
        rw [h65] at hlt; omega)
    · exact hJenc

/-- FrameCalc `Func.wp` proof for `kitten_assign`. -/
public theorem kitten_assign_wp (Γ : Env)
    (hAddTicks : Γ.Has "kitten_add_ticks" kittenAddTicksSpec) :
    ∀ args m Q X, kittenAssignSpec args m Q X →
      Func.wp Γ kitten_assign_body args m Q X := by
  rintro ⟨kPtr, lit, rsn, ⟨⟩⟩ m Q X
    ⟨E, P, ks, R, hE, hinv, hsync, hmv, hlit, hte, hun, hlvl0, hdec, hrsn_or, hm, hQ⟩
  have hac_b := kittenSub_acap_bounds hE
  have hmc_b := kittenSub_maxCl_bounds hE
  have hev := kittenSub_effV_bounds hE
  have hsh := kittenInv_shapes_at hE hinv hmv
  have hcl := kittenInv_clauses_at hE hinv hmv
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have h21 : (kittenHdrWords ks)[84 / 4]'(by omega) = E.mv32 := by rw [← hmv]; rfl
  have h23 : (kittenHdrWords ks)[92 / 4]'(by omega) = E.mc32 := by
    change ks.max_cl = E.mc32
    rw [hcl.max_cl_eq, ← kittenSub_mc32_toNat hE]; simp
  have h2 : (kittenHdrWords ks)[8 / 4]'(by omega) = ks.lvl := rfl
  have h4 : (kittenHdrWords ks)[16 / 4]'(by omega) = ks.trl_end := rfl
  have hnv_le := hcl.nv_le
  have hv := k1_bv32_div2_lt hlit
  have hnl := k1_bv32_xor1_lt hlit
  have hne_nl : lit.toNat ≠ (lit ^^^ 1#32).toNat := by
    rw [k1_bv32_xor_1]
    rcases k1_nat_xor1_cases lit.toNat with ⟨_, _⟩ | ⟨_, _⟩ <;>
      (change lit.toNat ≠ lit.toNat ^^^ 1; omega)
  have hvals_len := hsh.vals_len
  have hlvl_len := hsh.lvlArr_len
  have hrsn_len := hsh.rsn_len
  have htrl_len := hsh.trl_len
  have hfl_len := hsh.flags_len
  have hptr_lvl' : kPtr + BitVec.ofNat 64 32 * 4 = kPtr + BitVec.ofNat 64 (4 * E.oLvl) := rfl
  have hptr_rsn := k1_ptr_rsn kPtr hE
  have hptr_trl := k1_ptr_trl kPtr hE
  have hptr_fl := k1_ptr_flags kPtr hE
  have hptr_vals := k1_ptr_vals kPtr hE
  unfold Func.wp kitten_assign_body
  have hm_pre := k1_asgn_mem_to_pre hm
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      simp only [h21, h23, h4, hptr_rsn, hptr_trl, hptr_fl, hptr_vals]
      rw [h2, hptr_lvl']
    fsteps_nogrp
    ftactic =>
      rename_i m3 pk1_0 pk1_0_h _ hm3 m2 pk1 pk1_h _ hm2 m1 pk pk_h _ hm1
      clear hm3 hm2
      clear_value m3 m2 m1
      clear m3 m2
      let lvl0 : List (BitVec 32) := ks.lvlArr.set (lit >>> 1).toNat ks.lvl
      let vals0 : List (BitVec 8) := (ks.vals.set lit.toNat 1#8).set (lit ^^^ 1#32).toNat 2#8
      have hlvl0_eq : lvl0 = ks.lvlArr.set (lit >>> 1).toNat ks.lvl := rfl
      have hvals0_eq : vals0 = (ks.vals.set lit.toNat 1#8).set (lit ^^^ 1#32).toNat 2#8 := rfl
      have hpk_eq : pk = lvl0 := pk_h
      have hpk1_eq : pk1 = vals0 := by rw [pk1_h, pk1_0_h, hvals0_eq]
      rw [hpk_eq, hpk1_eq] at hm1
      clear_value lvl0 vals0
      refine wp_join_state1 (fun st : KittenState × BitVec 32 => st.2)
        (fun st m' => st.1.max_v = E.mv32 ∧
          K1AsgnMidOk E P kPtr ks st.1 lit rsn st.2 ∧
          (array (t := i32) kPtr (kittenHdrWords st.1) ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                    (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                      k1AsgnTailMem E kPtr ks st.1 R)))))) m')
        ?_ ?_
      · intro J ⟨ksB, stored_rsn⟩ m' ⟨hmvB, hmid, hm'⟩
        rw [Blocks.get_here]
        exact k1_asgn_tail_wp hE hlit hte hun hmvB hlvl0_eq hvals0_eq hmid hm' hQ
      · intro J hJ
        have hm1_mid := k1_asgn_pre_to_mid hm1
        clear hm1
        have hmid_self := k1_asgn_mid_self (kPtr := kPtr) hE hinv hsync hmv hlvl0 hdec hrsn_or
        have hfb : ∀ m', (array (t := i32) kPtr (kittenHdrWords ks) ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) lvl0 ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks.rsn ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks.trl ⋆
                  (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                    (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) vals0 ⋆
                      k1AsgnTailMem E kPtr ks ks R)))))) m' → J (rsn, ()) m' :=
          fun m' hm' => hJ (ks, rsn) m' ⟨hmv, hmid_self, hm'⟩
        have hfb_goal : J (rsn, ()) _ := hfb _ hm1_mid
        by_cases hk0 : ks.lvl = 0#32
        · by_cases hrsn_ne : rsn = 0xFFFFFFFF#32
          · sym =>
              fsteps_nogrp
              ftactic => exact hfb_goal
          · obtain ⟨hrsn_nc, hrsn_lits, hrsn_mem⟩ := hrsn_or.resolve_left hrsn_ne
            have hrsz_len : rsn.toNat < ks.clSz.length := by
              rw [hsh.clSz_len]; exact Nat.lt_of_lt_of_le hrsn_nc hcl.nc_le
            have hroff_len : rsn.toNat < ks.clOff.length := by
              rw [hsh.clOff_len]; exact Nat.lt_of_lt_of_le hrsn_nc hcl.nc_le
            have hptr_co := k1_asgn_ptr_cloff kPtr hE
            have hptr_csz := k1_ptr_clsz_step kPtr hE
            have hptr_ar := k1_ptr_arena_step kPtr hE
            have h1 : (kittenHdrWords ks)[4 / 4]'(by omega) = ks.nc := rfl
            have h13 : (kittenHdrWords ks)[52 / 4]'(by omega) = ks.alen := rfl
            have h14 : (kittenHdrWords ks)[56 / 4]'(by omega) = ks.acap := rfl
            have hm1_l := k1_asgn_to_learn hm1_mid
            clear hm1_mid
            c0_hfast_nogrp
            · simp only [hptr_co, hptr_csz, hptr_ar]
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_group J
                    (fun _ ⟨v, ⟨⟩⟩ m' hv => by rw [Blocks.get_here]; exact hv) ?_
                  intro J1 hJ1
                  have hfb_goal1 : J1 (rsn, ()) m1 := hJ1 _ _ hfb_goal
                  c0_hfast_nogrp
                  · sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group J1
                          (fun _ ⟨v, ⟨⟩⟩ m' hv => by rw [Blocks.get_here]; exact hv) ?_
                        intro J2 hJ2
                        have hfb_goal2 : J2 (rsn, ()) m1 := hJ2 _ _ hfb_goal1
                        c0_hfast_nogrp
                        · simp only [h1, h13, h14] at *
                          let rsz_raw : BitVec 32 := ks.clSz[rsn.toNat]
                          let rsz : BitVec 32 := rsz_raw &&& 16383#32
                          let roff : BitVec 32 := ks.clOff[rsn.toNat]
                          have hrsz_raw : ks.clSz[rsn.toNat]?.getD 0#32 = rsz_raw := by
                            rw [List.getElem?_eq_getElem hrsz_len, Option.getD_some]
                          have hrsz_eq : rsz.toNat = kittenClauseSize ks rsn.toNat := by
                            dsimp only [rsz]; unfold kittenClauseSize; rw [hrsz_raw]
                          have hroff_eq : roff.toNat = kittenClauseOff ks rsn.toNat := by
                            unfold kittenClauseOff
                            rw [List.getElem?_eq_getElem hroff_len, Option.getD_some]
                          have hgt1 :
                              BitVec.toNat 1 < (ks.clSz[rsn.toNat] &&& 16383#32).toNat := ‹_›
                          have hmc_cond : ks.nc.toNat < E.mc32.toNat := ‹_›
                          have hal_cond :
                              (ks.alen.toNat + (ks.clSz[rsn.toNat] &&& 16383#32).toNat +
                                BitVec.toNat 1) % 2^32 ≤ ks.acap.toNat := ‹_›
                          have hrsz_gt1 : 1 < rsz.toNat := hgt1
                          have hrsz_le16k : rsz.toNat ≤ 0x3FFF := by
                            dsimp only [rsz]; rw [BitVec.toNat_and]
                            exact Nat.le_trans Nat.and_le_right (by decide)
                          have hnc_lt : ks.nc.toNat < E.maxCl := by
                            have : ks.nc.toNat < E.mc32.toNat := hmc_cond
                            rwa [kittenSub_mc32_toNat hE] at this
                          have hacap_eq : ks.acap.toNat = E.acap := by
                            rw [hcl.acap_eq, BitVec.toNat_ofNat]
                            exact Nat.mod_eq_of_lt (by unfold Ref.dimacsBound at hac_b; omega)
                          have hal_rsz_le : ks.alen.toNat + rsz.toNat + 1 ≤ E.acap := by
                            have hsum_le :
                                (ks.alen.toNat + rsz.toNat + 1) % 2 ^ 32 ≤ ks.acap.toNat :=
                              hal_cond
                            rw [hacap_eq] at hsum_le
                            have := hcl.alen_le
                            have hlt2 : ks.alen.toNat + rsz.toNat + 1 < 2 ^ 32 := by
                              unfold Ref.dimacsBound at hac_b; omega
                            rwa [Nat.mod_eq_of_lt hlt2] at hsum_le
                          have har_len0 : ks.alen.toNat < ks.arena.length := by
                            rw [hsh.arena_len]; omega
                          have h4b : i32.bytes = 4 := rfl
                          have hptr_ar0 :
                              (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oArena) +
                                BitVec.setWidth 64 (ks.alen + 0) * 4)).val =
                              (kPtr + BitVec.ofNat 64 (4 * E.oArena)) +
                                BitVec.ofNat 64 (i32.bytes * ks.alen.toNat) := by
                            simp only [Arg.val, h4b]
                            congr 1
                            apply BitVec.eq_of_toNat_eq
                            have := hcl.alen_le; unfold Ref.dimacsBound at hac_b
                            simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                            omega
                          rw [k1_asgn_p3] at hm1_l
                          refine wp_store_array (by decide) hptr_ar0 har_len0 hm1_l
                            fun m_ar0 hm_ar0 => ?_
                          rw [← k1_asgn_p3] at hm_ar0
                          have hm_w := k1_asgn_learn_to_while hm_ar0
                          dsimp only [Arg.val] at hm_w
                          clear hm_ar0
                          t_wp_unfold
                          let ar0 := ks.arena.set ks.alen.toNat rsn
                          have har0_inv : K1AsgnWhileInv E kPtr ks lvl0 vals0 R roff rsz lit
                              (1#32, 0#32, ar0) m_ar0 := by
                            refine ⟨by simp, by simp, by simp,
                              fun ⟨_, hk, _⟩ => absurd hk (Nat.not_lt_zero _),
                              by simp [ar0, hsh.arena_len],
                              fun j hj => by
                                dsimp only [ar0]
                                rw [List.getElem?_set_ne (by omega)],
                              fun j hj => ?_, hm_w⟩
                            have hj0 : j = 0 := by
                              have : (1#32 : BitVec 32).toNat = 1 := rfl
                              rw [this] at hj; omega
                            subst hj0
                            dsimp only [ar0]
                            rw [Nat.add_zero, List.getElem?_set_self har_len0, Option.getD_some]
                            exact hrsn_nc
                          refine wp_while_state (ts := [i32, i32])
                            (α := BitVec 32 × BitVec 32 × List (BitVec 32))
                            (fun st => (st.1, (st.2.1, ())))
                            (fun st => rsz.toNat - st.2.1.toNat)
                            (K1AsgnWhileInv E kPtr ks lvl0 vals0 R roff rsz lit) ?_ ?_
                          · intro L2 hL2
                            exact wp_jump_state (proj := fun st => (st.1, (st.2.1, ())))
                              (1#32, 0#32, ar0) rfl (hL2 (1#32, 0#32, ar0) m_ar0 har0_inv)
                          · rintro L2 ⟨nant, ri, ar'⟩ m2 hInv ih
                            rw [Blocks.get_here]
                            obtain ⟨hri_le, hna_ge, hna_le, hseen_w, har'_len, har'_pre,
                              har'_ant, hm2_w⟩ := hInv
                            dsimp only at hri_le hna_ge hna_le hseen_w har'_len har'_pre
                            dsimp only at har'_ant hm2_w
                            c0_hfast_nogrp
                            · have hri_lt_n : ri.toNat < rsz.toNat := ‹_›
                              have hcl_wf_r := hcl.cl_wf rsn.toNat hrsn_nc
                              have hri_32 : roff.toNat + ri.toNat < 2 ^ 32 := by
                                unfold Ref.dimacsBound at hac_b; omega
                              have hro_ri_len : (roff + ri).toNat < ar'.length := by
                                rw [BitVec.toNat_add, Nat.mod_eq_of_lt hri_32, har'_len]
                                omega
                              have hptr_ro_ri :
                                  (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oArena) +
                                    BitVec.setWidth 64 (roff + ri) * 4#64)).val =
                                  (kPtr + BitVec.ofNat 64 (4 * E.oArena)) +
                                    BitVec.ofNat 64 (i32.bytes * (roff + ri).toNat) := by
                                simp only [Arg.val, h4b]
                                congr 1
                                apply BitVec.eq_of_toNat_eq
                                have : (roff + ri).toNat < E.acap := by
                                  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hri_32]; omega
                                unfold Ref.dimacsBound at hac_b
                                simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                                omega
                              rw [k1_asgn_p1] at hm2_w
                              refine wp_load_array (by decide) hptr_ro_ri hro_ri_len hm2_w ?_
                              rw [k1_asgn_p1] at hm2_w
                              let ol := ar'[(roff + ri).toNat]'hro_ri_len
                              have hol_eq_ar : ol = ks.arena[roff.toNat + ri.toNat]?.getD 0#32 := by
                                have hidx : (roff + ri).toNat = roff.toNat + ri.toNat := by
                                  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hri_32]
                                have hlt_al : (roff + ri).toNat < ks.alen.toNat := by omega
                                have := har'_pre (roff + ri).toNat hlt_al
                                rw [List.getElem?_eq_getElem hro_ri_len] at this
                                rw [← hidx]; dsimp only [ol]
                                rw [← this, Option.getD_some]
                              have hol_eq : ol =
                                  ks.arena[kittenClauseOff ks rsn.toNat + ri.toNat]?.getD 0#32 := by
                                rw [← hroff_eq]; exact hol_eq_ar
                              have hri1_eq : (ri + 1#32).toNat = ri.toNat + 1 := by
                                rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                                  Nat.mod_eq_of_lt (by omega)]
                              refine wp_join_group
                                (fun (p : BitVec 32 × PUnit) m3 =>
                                  ∃ ar'', K1AsgnWhileInv E kPtr ks lvl0 vals0 R roff rsz lit
                                    (p.1, ri + 1#32, ar'') m3)
                                (fun _ ⟨na', ⟨⟩⟩ m3 ⟨ar'', hInv'⟩ => by
                                  rw [Blocks.get_here]; c0_hfast_nogrp
                                  exact ih (na', ri + 1#32, ar'') m3
                                    (by dsimp only; rw [hri1_eq]; omega) hInv')
                                (fun J_in hJ_in => ?_)
                              c0_hfast_nogrp
                              · have hol_ne' : ol ≠ lit := ‹_›
                                obtain ⟨hol_lt, hol_rsn_len, hol_rsn_nc⟩ :=
                                  k1_asgn_orsn_ok hE hinv hsync hmv hrsn_nc hrsn_lits
                                    (by rw [← hrsz_eq]; exact hri_lt_n) hol_eq hol_ne'
                                have hptr_orsn :
                                    (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oRsn) +
                                      BitVec.setWidth 64 (ol >>> 1) * 4#64)).val =
                                    (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) +
                                      BitVec.ofNat 64 (i32.bytes * (ol >>> 1).toNat) := by
                                  simp only [Arg.val, h4b]
                                  congr 1
                                  apply BitVec.eq_of_toNat_eq
                                  have := hcl.nv_le; have := hev.2.1
                                  have := k1_bv32_div2_lt hol_lt
                                  simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                                  omega
                                refine wp_load_array (by decide) hptr_orsn hol_rsn_len hm2_w ?_
                                let orsn := ks.rsn[(ol >>> 1).toNat]'hol_rsn_len
                                have horsn_get :
                                    ks.rsn[(ol >>> 1).toNat]?.getD 0xFFFFFFFF#32 = orsn := by
                                  rw [List.getElem?_eq_getElem hol_rsn_len, Option.getD_some]
                                have hkeep : ∃ ar'',
                                    K1AsgnWhileInv E kPtr ks lvl0 vals0 R roff rsz lit
                                      (nant, ri + 1#32, ar'') m2 := by
                                  refine ⟨ar', by dsimp only; rw [hri1_eq]; exact hri_lt_n, hna_ge,
                                    by dsimp only; rw [hri1_eq]; omega,
                                    fun ⟨k, hk_lt, hk_eq⟩ => ?_,
                                    har'_len, har'_pre, har'_ant, hm2_w⟩
                                  rw [hri1_eq] at hk_lt
                                  have hk_ne : k ≠ ri.toNat := by
                                    intro hke; subst hke
                                    exact hol_ne' (by rw [hol_eq_ar]; exact hk_eq)
                                  dsimp only
                                  exact Nat.le_trans (hseen_w ⟨k, by omega, hk_eq⟩)
                                    (by rw [hri1_eq]; omega)
                                refine wp_join_group
                                  (fun (p : BitVec 32 × PUnit) m3 =>
                                    ∃ ar'', K1AsgnWhileInv E kPtr ks lvl0 vals0 R roff rsz lit
                                      (p.1, ri + 1#32, ar'') m3)
                                  (fun _ ⟨na', ⟨⟩⟩ m3 ⟨ar'', hInv'⟩ => by
                                    rw [Blocks.get_here]; exact hJ_in (na', ()) m3 ⟨ar'', hInv'⟩)
                                  (fun J_or hJ_or => ?_)
                                c0_hfast_nogrp
                                · have horsn_ne : orsn ≠ 0xFFFFFFFF#32 := ‹_›
                                  have hal_na_lt :
                                      (ks.alen.toNat + nant.toNat + BitVec.toNat 1) % 2^32 <
                                      ks.acap.toNat := ‹_›
                                  have horsn_nc : orsn.toNat < ks.nc.toNat := by
                                    rw [horsn_get] at hol_rsn_nc
                                    exact hol_rsn_nc horsn_ne
                                  have hna_sum_lt : ks.alen.toNat + nant.toNat + 1 < E.acap := by
                                    have hlt_a : (ks.alen.toNat + nant.toNat + 1) % 2 ^ 32 <
                                        ks.acap.toNat := hal_na_lt
                                    rw [hacap_eq] at hlt_a
                                    have hlt32 : ks.alen.toNat + nant.toNat + 1 < 2 ^ 32 := by
                                      have := hcl.alen_le; unfold Ref.dimacsBound at hac_b; omega
                                    rwa [Nat.mod_eq_of_lt hlt32] at hlt_a
                                  have hna_idx_lt : (ks.alen + nant).toNat < ar'.length := by
                                    rw [har'_len, BitVec.toNat_add]
                                    have hlt32 : ks.alen.toNat + nant.toNat < 2 ^ 32 := by
                                      unfold Ref.dimacsBound at hac_b; omega
                                    rw [Nat.mod_eq_of_lt hlt32]; omega
                                  have hptr_al_na :
                                      (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oArena) +
                                        BitVec.setWidth 64 (ks.alen + nant) * 4#64)).val =
                                      (kPtr + BitVec.ofNat 64 (4 * E.oArena)) +
                                        BitVec.ofNat 64 (i32.bytes * (ks.alen + nant).toNat) := by
                                    simp only [Arg.val, h4b]
                                    congr 1
                                    apply BitVec.eq_of_toNat_eq
                                    have : (ks.alen + nant).toNat < E.acap := by
                                      rw [← har'_len]; exact hna_idx_lt
                                    unfold Ref.dimacsBound at hac_b
                                    simp [BitVec.toNat_mul, BitVec.toNat_setWidth,
                                      BitVec.toNat_ofNat]
                                    omega
                                  rw [k1_asgn_p1] at hm2_w
                                  refine wp_store_array (by decide) hptr_al_na hna_idx_lt hm2_w
                                    fun m3 hm3_w => ?_
                                  rw [k1_asgn_p1] at hm3_w
                                  dsimp only [Arg.val] at hm3_w
                                  let ar'' := ar'.set (ks.alen + nant).toNat orsn
                                  have hal_na_eq :
                                      (ks.alen + nant).toNat = ks.alen.toNat + nant.toNat := by
                                    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by
                                      unfold Ref.dimacsBound at hac_b; omega)]
                                  have hna1_eq : (nant + 1#32).toNat = nant.toNat + 1 := by
                                    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                                      Nat.mod_eq_of_lt (by omega)]
                                  refine hJ_or (nant + 1#32, ()) m3 ⟨ar'', ?_⟩
                                  refine ⟨by dsimp only; rw [hri1_eq]; exact hri_lt_n,
                                    by dsimp only; rw [hna1_eq]; omega,
                                    by dsimp only; rw [hna1_eq, hri1_eq]; omega,
                                    fun ⟨k, hk_lt, hk_eq⟩ => ?_,
                                    by simp [ar'', har'_len],
                                    fun j hj => by
                                      dsimp only [ar'']
                                      rw [List.getElem?_set_ne (by rw [hal_na_eq]; omega)]
                                      exact har'_pre j hj,
                                    fun j hj => ?_, hm3_w⟩
                                  · rw [hri1_eq] at hk_lt
                                    have hk_ne : k ≠ ri.toNat := fun hke => by
                                      subst hke; exact hol_ne' (hol_eq_ar.trans hk_eq)
                                    dsimp only; rw [hna1_eq, hri1_eq]
                                    exact Nat.succ_le_succ (hseen_w ⟨k, by omega, hk_eq⟩)
                                  · rw [hna1_eq] at hj
                                    dsimp only [ar'']
                                    by_cases hj_lt : j < nant.toNat
                                    · rw [List.getElem?_set_ne (by rw [hal_na_eq]; omega)]
                                      exact har'_ant j hj_lt
                                    · have hj_eq : j = nant.toNat := by omega
                                      subst hj_eq
                                      rw [← hal_na_eq, List.getElem?_set_self hna_idx_lt,
                                        Option.getD_some]
                                      exact horsn_nc
                                · exact hJ_or (nant, ()) m2 hkeep
                                · exact hJ_or (nant, ()) m2 hkeep
                              · refine hJ_in (nant, ()) m2 ⟨ar',
                                  by dsimp only; rw [hri1_eq]; exact hri_lt_n,
                                  hna_ge, by dsimp only; rw [hri1_eq]; omega,
                                  fun _ => by dsimp only; rw [hri1_eq]; omega,
                                  har'_len, har'_pre, har'_ant, hm2_w⟩
                            · have hri_nlt : ¬ ri.toNat < rsz.toNat := ‹_›
                              have hri_eq : ri = rsz := BitVec.eq_of_toNat_eq (by omega)
                              obtain ⟨k_lit, hk_lit_lt, hk_lit_eq⟩ := k1_asgn_seen_of_mem hrsn_mem
                              rw [← hrsz_eq, ← hri_eq] at hk_lit_lt
                              rw [← hroff_eq] at hk_lit_eq
                              have hna_le_rsz : nant.toNat ≤ rsz.toNat := by
                                have := hseen_w ⟨k_lit, hk_lit_lt, hk_lit_eq⟩; omega
                              have hal_na_lt : ks.alen.toNat + nant.toNat < ar'.length := by
                                rw [har'_len]; omega
                              have hal_na_idx :
                                  (ks.alen + nant).toNat = ks.alen.toNat + nant.toNat := by
                                rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by
                                  unfold Ref.dimacsBound at hac_b; omega)]
                              have hptr_ar_lit :
                                  (Arg.var (t := i64) (kPtr + BitVec.ofNat 64 (4 * E.oArena) +
                                    BitVec.setWidth 64 (ks.alen + nant) * 4#64)).val =
                                  (kPtr + BitVec.ofNat 64 (4 * E.oArena)) +
                                    BitVec.ofNat 64 (i32.bytes * (ks.alen.toNat + nant.toNat)) := by
                                simp only [Arg.val, h4b]
                                rw [← hal_na_idx]
                                congr 1
                                apply BitVec.eq_of_toNat_eq
                                have : (ks.alen + nant).toNat < E.acap := by
                                  rw [← har'_len, hal_na_idx]; exact hal_na_lt
                                unfold Ref.dimacsBound at hac_b
                                simp [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
                                omega
                              rw [k1_asgn_p1] at hm2_w
                              refine wp_store_array (by decide) hptr_ar_lit hal_na_lt hm2_w
                                fun m3 hm3_w => ?_
                              rw [k1_asgn_p1] at hm3_w
                              dsimp only [Arg.val] at hm3_w
                              have hm3_l := k1_asgn_while_to_learn hm3_w
                              clear hm3_w
                              let arFin := ar'.set (ks.alen.toNat + nant.toNat) lit
                              have harFin_len : arFin.length = E.acap := by
                                simp [arFin, har'_len]
                              have harFin_pre : ∀ i < ks.alen.toNat, arFin[i]? = ks.arena[i]? :=
                                fun i hi => by
                                  dsimp only [arFin]; rw [List.getElem?_set_ne (by omega)]
                                  exact har'_pre i hi
                              have harFin_ant : ∀ j < nant.toNat,
                                  (arFin[ks.alen.toNat + j]?.getD 0#32).toNat < ks.nc.toNat :=
                                fun j hj => by
                                  dsimp only [arFin]; rw [List.getElem?_set_ne (by omega)]
                                  exact har'_ant j hj
                              have harFin_lit : arFin[ks.alen.toNat + nant.toNat]? = some lit := by
                                dsimp only [arFin]; exact List.getElem?_set_self hal_na_lt
                              exact k1_asgn_post_while_wp hAddTicks hE hinv hsync hmv hlit hk0
                                hrsn_ne hrsn_nc hrsn_lits hrsn_mem hlvl0_eq hvals0_eq hnc_lt
                                hrsz_le16k hna_le_rsz (by rw [← har'_len]; exact hal_na_lt)
                                harFin_len harFin_pre harFin_ant harFin_lit hm3_l
                                (fun ksL m' hmvL hmidL hmL =>
                                  hJ2 _ _ (hJ1 _ _ (hJ (ksL, ks.nc) _ ⟨hmvL, hmidL, hmL⟩)))
                        · exact hfb_goal2
                        · exact hfb_goal2
                  · exact hfb_goal1
            · exact hfb_goal
            · exact absurd hk0 ‹_›
        · sym =>
            fsteps_nogrp
            ftactic => exact hfb_goal

end LeanQbe.T.Examples.Kissat.Proofs.Kitten
