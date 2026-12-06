/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_flip_round
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_flip_literal
public import LeanQbe.T.Examples.Kissat.Spec.Lib.KittenFull
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.SimHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `kissat_sweep_flip_round`
(`Proofs.Sweep.kissat_sweep_flip_round`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Kitten

private theorem flip_lit0_lt (v nv : BitVec 32) (hv : v.toNat < nv.toNat) (_hnv : nv.toNat ≤ 8192) :
    (v <<< (1 : Nat)).toNat < 2 * nv.toNat := by
  grind

private theorem flip_lit1_lt (v nv : BitVec 32) (hv : v.toNat < nv.toNat) (hnv : nv.toNat ≤ 8192) :
    ((v <<< (1 : Nat)) ||| 1#32).toNat < 2 * nv.toNat := by
  have h1 : ((v <<< (1 : Nat)) ||| 1#32).toNat = (v.toNat * 2) ||| 1 := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft]
    simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : v.toNat * 2 < 2 ^ 32)]
  have h2 : (v.toNat * 2) ||| 1 = v.toNat * 2 + 1 := by
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      simp [show (v.toNat * 2) / 2 = v.toNat by omega,
        show (v.toNat * 2 + 1) / 2 = v.toNat by omega,
        show (1 : Nat) / 2 = 0 from rfl]
  rw [h1, h2]; omega

private theorem flip_wrap_sub_lt (a b nv : BitVec 32) (ha : a.toNat < nv.toNat)
    (hb : b.toNat < nv.toNat) (hnv : nv.toNat ≤ 8192) (hc : nv.toNat ≤ (a + b).toNat) :
    (a + b - nv).toNat < nv.toNat := by
  grind

private theorem flip_tailEq_refl (L : KittenLayout) (ks : KittenState) :
    kittenTailEq L ks ks :=
  ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem flip_tailEq_trans {L : KittenLayout} {ks0 ks1 ks2 : KittenState}
    (h01 : kittenTailEq L ks0 ks1) (h12 : kittenTailEq L ks1 ks2) :
    kittenTailEq L ks0 ks2 :=
  ⟨h12.1.trans h01.1, h12.2.1.trans h01.2.1, fun v hv1 hv2 => by
    have a := h01.2.2 v hv1 hv2
    have b := h12.2.2 v (h01.1 ▸ hv1) (h01.2.1 ▸ hv2)
    exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1,
      b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.1.trans a.2.2.2.2.1,
      b.2.2.2.2.2.1.trans a.2.2.2.2.2.1, b.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.1,
      b.2.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.trans a.2.2.2.2.2.2.2.2⟩⟩

/-- FrameCalc WP soundness proof for `kissat_sweep_flip_round`. -/
public theorem kissat_sweep_flip_round_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (hFlip : Γ.Has "kitten_flip_literal" kittenFlipLiteralFullSpec) :
    ∀ args m Q X, sweepFlipRoundSpec args m Q X →
      Func.wp Γ kissat_sweep_flip_round_body args m Q X := by
  rintro ⟨hp, nv, ⟨⟩⟩ m Q X
    ⟨h, scr, P, R, hkOk, hscr_len, hinv, hnv, hm, hQ⟩
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  obtain ⟨ks, hks⟩ : ∃ ks, ks = kittenStateOfScratch L scr := ⟨_, rfl⟩
  rw [← hks] at hinv hnv
  have hcap_lt : h.scratch_cap.toNat < dimacsBound := hkOk.toBounds.scratch_cap_lt
  have hmin_scr : kittenMinScr ≤ h.scratch_cap.toNat := sim_minScr_of_kInv (hks ▸ hinv)
  have hL : L.Valid := kittenLayoutOfCap_valid hmin_scr hcap_lt
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hmin_scr
  have hmv_eq :
      (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 = L.mv32 :=
    sim_mv32_eq hmin_scr
  have hmv_nat : L.mv32.toNat = L.maxV := kittenLayout_mv32_toNat hL
  unfold Func.wp kissat_sweep_flip_round_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        exact hQ 0#32 scr m hscr_len (fun _ _ => rfl) (hks ▸ hinv) (hks ▸ hnv)
          (hks ▸ flip_tailEq_refl L ks) rfl rfl rfl hm
    · ftactic =>
        apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hMaxV
        dsimp only [kittenMaxVarsSpec]
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact hQ 0#32 scr m hscr_len (fun _ _ => rfl) (hks ▸ hinv) (hks ▸ hnv)
                (hks ▸ flip_tailEq_refl L ks) rfl rfl rfl hm
          · ftactic =>
              exact hQ 0#32 scr m hscr_len (fun _ _ => rfl) (hks ▸ hinv) (hks ▸ hnv)
                (hks ▸ flip_tailEq_refl L ks) rfl rfl rfl hm
          · ftactic =>
              have hnv_nz : nv ≠ 0#32 := by assumption
              have hnv_pos : 0 < nv.toNat := Nat.pos_of_ne_zero fun hz =>
                hnv_nz (by exact BitVec.eq_of_toNat_eq (by simp [hz]))
              let E := kittenSubOf L ks.max_v.toNat
              have hE : E.Valid := kittenSubOf_valid hL ks.max_v.toNat
              have hE_eff : E.effV = ks.max_v.toNat := kittenSubOf_effV hinv.heff
              have hE_mv : ks.max_v = E.mv32 := by
                dsimp only [E, KittenSub.mv32]; rw [hE_eff]; simp
              have hE_eq : kittenSubOfSlab L (scr.drop L.k6Base) = E := by
                dsimp only [E]; rw [hks]; rfl
              have hscr_L : scr.length = L.scrLen := hscr_len.trans hL_scr.symm
              have hks_slab : KittenState.ofSlab L (scr.drop L.k6Base) = ks := hks.symm
              have hnv_le_mv : nv.toNat ≤ ks.max_v.toNat := by
                rw [← hnv, ← hE_eff]; exact hinv.clauses.nv_le
              have hnv_le_L : nv.toNat ≤ L.maxV := by
                have := hinv.heff; change 256 ≤ _ ∧ _ ≤ L.maxV ∧ _ at this; omega
              have hnv_lt31 : nv.toNat ≤ 8192 := by
                have := (kittenMaxVars_bounds hmin_scr).2.1; omega
              rw [array_scratch_eq_kitten hL hscr_L, hE_eq, hks_slab, kittenMem_eq_sim] at hm
              have hkPtr := sim_kPtr_eq L hL h.scratch_buf
              have hsh_ks : ks.ShapesOk E := hinv.shapes
              have hkh_len : (kittenHdrWords ks).length = 32 :=
                kittenHdrWords_length hsh_ks.hdrTail_len
              rw [hmv_eq, hkPtr]
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine wp_join_state_pure (α := BitVec 32) (fun r => (r, ()))
                    (fun _ => True) ?_ ?_
                  · rintro J rs0 -
                    rw [Blocks.get_here]; dsimp only
                    rw [← kittenMem_eq_sim, ← hks_slab, ← hE_eq,
                      ← array_scratch_eq_kitten hL hscr_L] at hm
                    have hrs1_u : (xorshift32Step rs0).toNat < 2 ^ 32 := BitVec.isLt _
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        let start := xorshift32Step rs0 % nv
                        have hstart_lt : start.toNat < nv.toNat := by
                          dsimp only [start]; exact Nat.mod_lt _ hnv_pos
                        refine wp_loop_inv (ts := [i32, i64, i32, i32])
                          (fun (_rs, _rbits, _flipped, step, ()) ml =>
                            step.toNat ≤ nv.toNat ∧
                            ∃ scr1 : List (BitVec 32),
                              scr1.length = h.scratch_cap.toNat ∧
                              (∀ i < L.k6Base, scr1[i]? = scr[i]?) ∧
                              KittenInv L P (kittenStateOfScratch L scr1) ∧
                              (kittenStateOfScratch L scr1).nv = nv ∧
                              kittenTailEq L ks (kittenStateOfScratch L scr1) ∧
                              (kittenStateOfScratch L scr1).nassump = ks.nassump ∧
                              kittenAssumpLits (kittenStateOfScratch L scr1) =
                                kittenAssumpLits ks ∧
                              (kittenStateOfScratch L scr1).neq = ks.neq ∧
                              (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr1 ⋆ R) ml)
                          (fun (_, _, _, step, ()) _ => nv.toNat - step.toNat) ?_ ?_
                        · intro _ hJ
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              exact ⟨Nat.zero_le _, scr, hscr_len, fun _ _ => rfl, hks ▸ hinv,
                                hks ▸ hnv, hks ▸ flip_tailEq_refl L ks, hks ▸ rfl, hks ▸ rfl,
                                hks ▸ rfl, hm⟩
                        · rintro _ ⟨rs, rbits, flipped, step, ⟨⟩⟩ ml
                            ⟨hstep_le, scr1, hscr1_len, hpre1, hinv1, hnv1, htl1, hna1, haL1,
                              hneq1, hml⟩ hJ
                          rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                refine wp_join_state_pure (α := BitVec 32 × BitVec 64)
                                  (fun (r, b) => (r, b, ())) (fun _ => True) ?_ ?_
                                · rintro J2 ⟨rs', rbits'⟩ -
                                  rw [Blocks.get_here]; dsimp only
                                  have hstep_lt : step.toNat < nv.toNat := by assumption
                                  have hstep1 : (step + 1).toNat = step.toNat + 1 := by grind
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      let PostRB : List (BitVec 32) × BitVec 32 → Mem 64 → Prop :=
                                        fun (scr', _fl') ml =>
                                          scr'.length = h.scratch_cap.toNat ∧
                                          (∀ i < L.k6Base, scr'[i]? = scr[i]?) ∧
                                          KittenInv L P (kittenStateOfScratch L scr') ∧
                                          (kittenStateOfScratch L scr').nv = nv ∧
                                          kittenTailEq L ks (kittenStateOfScratch L scr') ∧
                                          (kittenStateOfScratch L scr').nassump = ks.nassump ∧
                                          kittenAssumpLits (kittenStateOfScratch L scr') =
                                            kittenAssumpLits ks ∧
                                          (kittenStateOfScratch L scr').neq = ks.neq ∧
                                          (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
                                            R) ml
                                      refine wp_join_state1 (fun st => st.2) PostRB ?_ ?_
                                      · rintro J_out ⟨scr_out, fl_out⟩ ml
                                          ⟨hscrO, hpreO, hinvO, hnvO, htlO, hnaO, haLO, hneqO, hmO⟩
                                        rw [Blocks.get_here]; dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic => rw [hstep1]; omega
                                          · ftactic =>
                                              exact ⟨by omega, scr_out, hscrO, hpreO, hinvO,
                                                hnvO, htlO, hnaO, haLO, hneqO, hmO⟩
                                      · intro _ hJ_out
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              refine wp_join_state_pure (ts := [i32])
                                                (α := BitVec 32) (fun v => (v, .unit))
                                                (fun v => v.toNat < nv.toNat) ?_ ?_
                                              · rintro J3 v hv_lt
                                                rw [Blocks.get_here]; dsimp only
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    refine wp_join_state_pure (ts := [i32])
                                                      (α := BitVec 32) (fun lit => (lit, .unit))
                                                      (fun lit => lit.toNat < 2 * nv.toNat) ?_ ?_
                                                    · rintro J4 lit hlit_lt
                                                      rw [Blocks.get_here]; dsimp only
                                                      sym =>
                                                        fsteps_nogrp
                                                        ftactic =>
                                                          refine wp_join_state1 (fun st => st.2)
                                                            PostRB ?_ ?_
                                                          · rintro _ ⟨scr_t, fl_t⟩ ml_t hst_t
                                                            rw [Blocks.get_here]
                                                            exact hJ_out (scr_t, fl_t) ml_t hst_t
                                                          · intro _ hJ_tmp
                                                            sym =>
                                                              fsteps_nogrp
                                                              ftactic =>
                                                                apply wp_call_of_spec
                                                                dsimp only [vals, Arg.val]
                                                                apply hFlip
                                                                refine ⟨P, h, scr1, R,
                                                                  ⟨hmin_scr, hcap_lt, hscr1_len,
                                                                    hinv1,
                                                                    by rw [hnv1]; exact hlit_lt⟩,
                                                                  hml,
                                                                  fun ok scr2 m2 hpost hm2 => by
                                                                    have htl2 := flip_tailEq_trans
                                                                      htl1 hpost.tail_eq
                                                                    have hpre2 : ∀ i < L.k6Base,
                                                                        scr2[i]? = scr[i]? :=
                                                                      fun i hi =>
                                                                      (hpost.prefix_eq i hi).trans
                                                                        (hpre1 i hi)
                                                                    sym =>
                                                                      fsteps_nogrp
                                                                      · ftactic =>
                                                                          exact hJ_tmp
                                                                            (scr2, flipped + 1) m2
                                                                            ⟨hpost.scr_len, hpre2,
                                                                             hpost.inv,
                                                                             hpost.nv_eq.trans hnv1,
                                                                             htl2,
                                                                             hpost.nassump_eq.trans
                                                                               hna1,
                                                                             hpost.assump_eq.trans
                                                                               haL1,
                                                                             hpost.neq_eq.trans
                                                                               hneq1, hm2⟩
                                                                      · ftactic =>
                                                                          exact hJ_tmp
                                                                            (scr2, flipped) m2
                                                                            ⟨hpost.scr_len, hpre2,
                                                                             hpost.inv,
                                                                             hpost.nv_eq.trans hnv1,
                                                                             htl2,
                                                                             hpost.nassump_eq.trans
                                                                               hna1,
                                                                             hpost.assump_eq.trans
                                                                               haL1,
                                                                             hpost.neq_eq.trans
                                                                               hneq1, hm2⟩⟩
                                                    · intro _ hJ4
                                                      obtain ⟨ks1, hks1⟩ : ∃ ks1,
                                                          ks1 = kittenStateOfScratch L scr1 :=
                                                        ⟨_, rfl⟩
                                                      rw [← hks1] at hinv1 hnv1 htl1
                                                      let E1 := kittenSubOf L ks1.max_v.toNat
                                                      have hE1 : E1.Valid :=
                                                        kittenSubOf_valid hL ks1.max_v.toNat
                                                      have hE1_eff : E1.effV = ks1.max_v.toNat :=
                                                        kittenSubOf_effV hinv1.heff
                                                      have hE1_eq_E : E1 = E := by
                                                        dsimp only [E1, E]; rw [htl1.2.1]
                                                      have hE1_eq :
                                                          kittenSubOfSlab L (scr1.drop L.k6Base) =
                                                            E1 := by
                                                        dsimp only [E1]; rw [hks1]; rfl
                                                      have hscr1_L : scr1.length = L.scrLen :=
                                                        hscr1_len.trans hL_scr.symm
                                                      have hks1_slab :
                                                          KittenState.ofSlab L
                                                            (scr1.drop L.k6Base) = ks1 := hks1.symm
                                                      have hsh1 : ks1.ShapesOk E1 := hinv1.shapes
                                                      have hnv1_le : nv.toNat ≤ E1.effV := by
                                                        rw [hE1_eff, ← hnv1]
                                                        have := hinv1.clauses.nv_le
                                                        rw [hE1_eff] at this; exact this
                                                      have hv_vals :
                                                          (v <<< (1 : Nat)).toNat <
                                                            ks1.vals.length := by
                                                        rw [hsh1.vals_len]; grind
                                                      have hvals0_ptr :=
                                                        swp_ptr_vals (L.kPtr h.scratch_buf) hE
                                                      have h21_0 : (kittenHdrWords ks)[21]'(by
                                                          rw [hkh_len]; omega) = E.mv32 := hE_mv
                                                      rw [array_scratch_eq_kitten hL hscr1_L,
                                                        hE1_eq, hks1_slab, kittenMem_eq_sim] at hml
                                                      rw [h21_0, hvals0_ptr, ← hE1_eq_E]
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic =>
                                                            rw [← kittenMem_eq_sim, ← hks1_slab,
                                                              ← hE1_eq, ← array_scratch_eq_kitten hL
                                                                hscr1_L] at hml
                                                            exact flip_lit0_lt v nv hv_lt hnv_lt31
                                                        · ftactic =>
                                                            rw [← kittenMem_eq_sim, ← hks1_slab,
                                                              ← hE1_eq, ← array_scratch_eq_kitten hL
                                                                hscr1_L] at hml
                                                            exact flip_lit1_lt v nv hv_lt hnv_lt31
                                              · intro _ hJ3
                                                sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                      have hst_lt :
                                                          ((rs0 ^^^ rs0 <<< 13 ^^^
                                                            (rs0 ^^^ rs0 <<< 13) >>> 17 ^^^
                                                            (rs0 ^^^ rs0 <<< 13 ^^^
                                                            (rs0 ^^^ rs0 <<< 13) >>> 17) <<< 5) %
                                                            nv).toNat < nv.toNat := by
                                                        rw [BitVec.toNat_umod]
                                                        exact Nat.mod_lt _ hnv_pos
                                                      have hc1 : nv.toNat ≤
                                                          (((rs0 ^^^ rs0 <<< 13 ^^^
                                                            (rs0 ^^^ rs0 <<< 13) >>> 17 ^^^
                                                            (rs0 ^^^ rs0 <<< 13 ^^^
                                                            (rs0 ^^^ rs0 <<< 13) >>> 17) <<< 5) %
                                                            nv).toNat + step.toNat) % 2 ^ 32 := by
                                                        assumption
                                                      have hc2 : nv.toNat ≤
                                                          ((rs0 ^^^ rs0 <<< 13 ^^^
                                                            (rs0 ^^^ rs0 <<< 13) >>> 17 ^^^
                                                            (rs0 ^^^ rs0 <<< 13 ^^^
                                                            (rs0 ^^^ rs0 <<< 13) >>> 17) <<< 5) %
                                                            nv + step).toNat := by
                                                        rw [BitVec.toNat_add]; exact hc1
                                                      exact flip_wrap_sub_lt _ step nv hst_lt
                                                        hstep_lt hnv_lt31 hc2
                                                  · ftactic =>
                                                      rw [BitVec.toNat_add]
                                                      have hc1 : ¬nv.toNat ≤
                                                          (((rs0 ^^^ rs0 <<< 13 ^^^
                                                            (rs0 ^^^ rs0 <<< 13) >>> 17 ^^^
                                                            (rs0 ^^^ rs0 <<< 13 ^^^
                                                            (rs0 ^^^ rs0 <<< 13) >>> 17) <<< 5) %
                                                            nv).toNat + step.toNat) % 2 ^ 32 := by
                                                        assumption
                                                      omega
                                          · ftactic =>
                                              exact hJ_out (scr1, flipped) ml
                                                ⟨hscr1_len, hpre1, hinv1, hnv1, htl1, hna1, haL1,
                                                  hneq1, hml⟩
                                · intro _ hJ2
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => exact hJ2 (_, _) trivial
                                    · ftactic => exact hJ2 (_, _) trivial
                                    · ftactic => exact hJ2 (_, _) trivial
                            · ftactic =>
                                obtain ⟨ks1, hks1⟩ :
                                    ∃ ks1, ks1 = kittenStateOfScratch L scr1 := ⟨_, rfl⟩
                                rw [← hks1] at hinv1 hnv1 htl1 hna1 haL1 hneq1
                                let E1 := kittenSubOf L ks1.max_v.toNat
                                have hE1 : E1.Valid := kittenSubOf_valid hL ks1.max_v.toNat
                                have hE1_eff : E1.effV = ks1.max_v.toNat :=
                                  kittenSubOf_effV hinv1.heff
                                have hE1_mv : ks1.max_v = E1.mv32 := by
                                  dsimp only [E1, KittenSub.mv32]; rw [hE1_eff]; simp
                                have hE1_eq : kittenSubOfSlab L (scr1.drop L.k6Base) = E1 := by
                                  dsimp only [E1]; rw [hks1]; rfl
                                have hscr1_L : scr1.length = L.scrLen :=
                                  hscr1_len.trans hL_scr.symm
                                have hks1_slab : KittenState.ofSlab L (scr1.drop L.k6Base) = ks1 :=
                                  hks1.symm
                                have hsh1 : ks1.ShapesOk E1 := hinv1.shapes
                                have hkh1_len : (kittenHdrWords ks1).length = 32 :=
                                  kittenHdrWords_length hsh1.hdrTail_len
                                have h25_inb : (25 : Nat) < (kittenHdrWords ks1).length := by
                                  rw [hkh1_len]; omega
                                rw [array_scratch_eq_kitten hL hscr1_L, hE1_eq, hks1_slab,
                                  kittenMem_eq_sim] at hml
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    rename_i m_end pk1 hpk1 _ hm_end
                                    let ks2 : KittenState :=
                                      { ks1 with hdrTail := ks1.hdrTail.set 0 rs }
                                    have hks2_hdr :
                                        (kittenHdrWords ks1).set 25 rs = kittenHdrWords ks2 :=
                                      sim_hdr_set_rs ks1 rs
                                    have hfl1_addr :
                                        L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E1.oFlags) =
                                          BitVec.ofNat 64 (E1.oFlags * 4) +
                                            L.kPtr h.scratch_buf := by grind
                                    have hvl1_addr :
                                        L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E1.oVals) =
                                          BitVec.ofNat 64 (E1.oVals * 4) +
                                            L.kPtr h.scratch_buf := by grind
                                    have hm2 : (Eq (h.At hp) ⋆
                                        array (t := i32) h.scratch_buf (scr1.take L.k6Base) ⋆
                                        kittenMem E1 (L.kPtr h.scratch_buf) ks2 ⋆ R) m_end := by
                                      rw [kittenMem_eq_sim]
                                      dsimp only [FullHdr.At]
                                      rw [hpk1, hks2_hdr] at hm_end
                                      have hfl2 : ks2.flags = ks1.flags := rfl
                                      have hvs2 : ks2.vals = ks1.vals := rfl
                                      have hsr2 : kittenSimRest E1 (L.kPtr h.scratch_buf) ks2 =
                                          kittenSimRest E1 (L.kPtr h.scratch_buf) ks1 := rfl
                                      rw [hfl2, hvs2, hsr2]
                                      refine sep_cast hm_end ?_
                                      simp only [← sep_assoc]
                                    have hsh2 : ks2.ShapesOk E1 :=
                                      { hsh1 with
                                        hdrTail_len := by
                                          dsimp only [ks2]; simp [hsh1.hdrTail_len] }
                                    have hinv2 : KittenInv L P ks2 :=
                                      kittenInv_set_hdrTail0 rs hinv1
                                    have htl2 : kittenTailEq L ks ks2 :=
                                      flip_tailEq_trans htl1 (kittenTailEq_set_hdrTail0 ks1 rs)
                                    have hmv2 : ks2.max_v = E1.mv32 := hE1_mv
                                    have hj := sim_join_scratch (R0 := Eq (h.At hp) ⋆ R)
                                      hL_scr hscr1_len hE1 (kittenSubOf_cap L ks1.max_v.toNat)
                                      hsh2 hmv2 (sep_cast hm2 (by ac_rfl))
                                    dsimp only at hj
                                    rcases hj with ⟨hscr2_len, hpre2_1, hof2, hm_arr⟩
                                    have hpre2 : ∀ i < L.k6Base,
                                        (scr1.take L.k6Base ++ kittenToSlab ks2)[i]? =
                                          scr[i]? := fun i hi =>
                                      (hpre2_1 i hi).trans (hpre1 i hi)
                                    refine hQ flipped (scr1.take L.k6Base ++ kittenToSlab ks2)
                                      m_end hscr2_len hpre2 ?_ ?_ ?_ ?_ ?_ ?_
                                      (sep_cast hm_arr (by ac_rfl))
                                    · rw [hof2]; exact hinv2
                                    · rw [hof2]; exact hnv1
                                    · rw [hof2, ← hks]; exact htl2
                                    · rw [hof2, ← hks]; exact hna1
                                    · rw [hof2, ← hks]; exact haL1
                                    · rw [hof2, ← hks]; exact hneq1
                  · intro _ hJ
                    sym =>
                      fsteps_nogrp
                      · ftactic => trivial
                      · ftactic => trivial

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
