/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Sweep
public import LeanQbe.T.Examples.Kissat.Spec.Sweep.kissat_sweep_randomize_phases
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Mem
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.SimHelpers
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# FrameCalc WP Soundness Proof for `kissat_sweep_randomize_phases`
(`Proofs.Sweep.kissat_sweep_randomize_phases`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Sweep

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0HeadStep
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Spec.Sweep
open LeanQbe.T.Examples.Kissat.Src.Sweep
open LeanQbe.T.Examples.Kissat.Proofs.Kitten

private theorem randPh_with_flags_eq (ks : KittenState) :
    { ks with flags := ks.flags } = ks := by
  cases ks; rfl

private theorem randPh_tailEq_refl (L : KittenLayout) (ks : KittenState) :
    kittenTailEq L ks ks :=
  ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem randPh_tailEq_trans {L : KittenLayout} {ks0 ks1 ks2 : KittenState}
    (h01 : kittenTailEq L ks0 ks1) (h12 : kittenTailEq L ks1 ks2) :
    kittenTailEq L ks0 ks2 :=
  ⟨h12.1.trans h01.1, h12.2.1.trans h01.2.1, fun v hv1 hv2 => by
    have a := h01.2.2 v hv1 hv2
    have b := h12.2.2 v (h01.1 ▸ hv1) (h01.2.1 ▸ hv2)
    exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1,
      b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.1.trans a.2.2.2.2.1,
      b.2.2.2.2.2.1.trans a.2.2.2.2.2.1, b.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.1,
      b.2.2.2.2.2.2.2.1.trans a.2.2.2.2.2.2.2.1, b.2.2.2.2.2.2.2.2.trans a.2.2.2.2.2.2.2.2⟩⟩

private theorem randPh_rest_props (vars : BitVec 32) (_hv : vars.toNat < 2 ^ 31) :
    (vars &&& ~~~63#32).toNat ≤ vars.toNat ∧ (vars &&& ~~~63#32).toNat % 64 = 0 := by
  have heq : vars &&& ~~~63#32 = (vars >>> (6 : Nat)) <<< (6 : Nat) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight]
    by_cases h6 : i < 6
    · have ht : (63#32 : BitVec 32).getLsbD i = true := by
        have hall : (List.range 6).all (fun j => (63#32 : BitVec 32).getLsbD j) = true := by decide
        exact (List.all_eq_true.mp hall) i (List.mem_range.mpr h6)
      simp [h6, ht]
    · have hf : (63#32 : BitVec 32)[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat]
        have h2p : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : (63#32 : BitVec 32).toNat < 2 ^ 6) h2p)]
        rfl
      have hsub : 6 + (i - 6) = i := by omega
      simp [h6, hf, hi, hsub]
  rw [heq, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have hlt : vars.toNat / 2 ^ 6 * 2 ^ 6 < 2 ^ 32 := by have := vars.isLt; omega
  rw [Nat.mod_eq_of_lt hlt]; omega

private theorem randPh_bit_and1_32 (x : BitVec 32) : (x &&& 1#32) &&& 1#32 = x &&& 1#32 := by
  grind

private theorem randPh_bit_and1_64 (x : BitVec 64) :
    (BitVec.setWidth 32 (x &&& 1#64)) &&& 1#32 = BitVec.setWidth 32 (x &&& 1#64) := by
  grind

private theorem randPh_set_congr (fls : List (BitVec 32)) (bit : BitVec 32) {n m : Nat}
    (hn : n < fls.length) (hm : m < fls.length) (heq : n = m) :
    fls.set n ((fls[n]'hn &&& ~~~1#32) ||| bit) =
      fls.set m ((fls[m]'hm &&& ~~~1#32) ||| bit) := by
  subst heq; rfl

private theorem randPh_step_flag {L : KittenLayout} {P : (Nat → Bool) → Prop}
    {ks : KittenState} {fls : List (BitVec 32)} {idx bit : BitVec 32}
    (hflL : fls.length = ks.max_v.toNat)
    (hknv_mv : ks.nv.toNat ≤ ks.max_v.toNat)
    (hinv1 : KittenInv L P { ks with flags := fls })
    (htl1 : kittenTailEq L ks { ks with flags := fls })
    (hidx_lt : idx.toNat < ks.nv.toNat)
    (hbit : bit &&& 1#32 = bit) :
    let v := (fls[idx.toNat]'(by omega) &&& ~~~1#32) ||| bit
    let fls' := fls.set idx.toNat v
    fls'.length = ks.max_v.toNat ∧
    KittenInv L P { ks with flags := fls' } ∧
    kittenTailEq L ks { ks with flags := fls' } := by
  intro v fls'
  have hinv2 := kittenInv_set_flags_bit0 (i := idx.toNat) (by dsimp only; omega) bit hinv1
  have htl2 := kittenTailEq_set_flags (L := L) (ks := { ks with flags := fls })
    (i := idx.toNat) hidx_lt v
  refine ⟨by simp [fls', hflL], ?_, randPh_tailEq_trans htl1 htl2⟩
  dsimp only [fls', v]
  simpa [List.getElem?_eq_getElem (by omega : idx.toNat < fls.length), hbit] using hinv2

/-- FrameCalc WP soundness proof for `kissat_sweep_randomize_phases`. -/
public theorem kissat_sweep_randomize_phases_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec) :
    ∀ args m Q X, sweepRandPhasesSpec args m Q X →
      Func.wp Γ kissat_sweep_randomize_phases_body args m Q X := by
  rintro ⟨hp, nv, ⟨⟩⟩ m Q X
    ⟨h, gu, scr, P, R, hcap_lt, hgu_len, hscr_len, hinv, _hnv_L, hm, hQ⟩
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  obtain ⟨ks, hks⟩ : ∃ ks, ks = kittenStateOfScratch L scr := ⟨_, rfl⟩
  rw [← hks] at hinv
  have hmin_scr : kittenMinScr ≤ h.scratch_cap.toNat := sim_minScr_of_kInv (hks ▸ hinv)
  have hL : L.Valid := kittenLayoutOfCap_valid hmin_scr hcap_lt
  have hL_scr : L.scrLen = h.scratch_cap.toNat := kittenLayoutOfCap_scrLen hmin_scr
  have hmv_eq :
      (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)).setWidth 32 = L.mv32 :=
    sim_mv32_eq hmin_scr
  have hmv_nat : L.mv32.toNat = L.maxV := kittenLayout_mv32_toNat hL
  unfold Func.wp kissat_sweep_randomize_phases_body
  sym =>
    fsteps_nogrp
    ftactic =>
      c0_hcall hMaxV
      dsimp only [kittenMaxVarsSpec]
      sym =>
        fsteps_nogrp
        · ftactic =>
            exact hQ gu scr m hgu_len hscr_len (fun _ _ _ _ => rfl) (fun _ _ => rfl)
              (hks ▸ hinv) rfl (hks ▸ randPh_tailEq_refl L ks) rfl rfl rfl hm
        · ftactic =>
            exact hQ gu scr m hgu_len hscr_len (fun _ _ _ _ => rfl) (fun _ _ => rfl)
              (hks ▸ hinv) rfl (hks ▸ randPh_tailEq_refl L ks) rfl rfl rfl hm
        · ftactic =>
            let E := kittenSubOf L ks.max_v.toNat
            have hE : E.Valid := kittenSubOf_valid hL ks.max_v.toNat
            have hE_eff : E.effV = ks.max_v.toNat := kittenSubOf_effV hinv.heff
            have hE_mv : ks.max_v = E.mv32 := by
              dsimp only [E, KittenSub.mv32]; rw [hE_eff]; simp
            have hE_eq : kittenSubOfSlab L (scr.drop L.k6Base) = E := by
              dsimp only [E]; rw [hks]; rfl
            have hscr_L : scr.length = L.scrLen := hscr_len.trans hL_scr.symm
            have hks_slab : KittenState.ofSlab L (scr.drop L.k6Base) = ks := hks.symm
            rw [array_scratch_eq_kitten hL hscr_L, hE_eq, hks_slab, kittenMem_eq_sim] at hm
            have hkPtr := sim_kPtr_eq L hL h.scratch_buf
            have hflags_ptr := swp_ptr_flags (L.kPtr h.scratch_buf) hE
            have hfl_addr :
                L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oFlags) =
                  BitVec.ofNat 64 (E.oFlags * 4) + L.kPtr h.scratch_buf := by grind
            have hvl_addr :
                L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals) =
                  BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf := by grind
            have hsh_ks : ks.ShapesOk E := hinv.shapes
            have hkh_len : (kittenHdrWords ks).length = 32 :=
              kittenHdrWords_length hsh_ks.hdrTail_len
            have hknv_mv : ks.nv.toNat ≤ ks.max_v.toNat := by
              rw [← hE_eff]; exact hinv.clauses.nv_le
            have hmv_lt31 : ks.max_v.toNat < 2 ^ 31 := by
              have h1 := hinv.heff.2.1; have h2 := hL.2.1
              change ks.max_v.toNat ≤ L.maxV at h1; omega
            have hfl_len : ks.flags.length = ks.max_v.toNat := by
              rw [hsh_ks.flags_len, hE_eff]
            have hfl_ptr_simp : L.kPtr h.scratch_buf +
                BitVec.setWidth 64 ((32 : BitVec 32) + (6 : BitVec 32) * E.mv32) * 4 =
                BitVec.ofNat 64 (E.oFlags * 4) + L.kPtr h.scratch_buf := by
              rw [hflags_ptr, hfl_addr]
            have h21_idx : (kittenHdrWords ks)[21]'(by omega) = E.mv32 := hE_mv
            have h0_idx : (kittenHdrWords ks)[0]'(by omega) = ks.nv := rfl
            rw [hmv_eq, hkPtr]
            sym =>
              fsteps_nogrp
              ftactic =>
                rw [h21_idx, hfl_ptr_simp]
                refine wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun x => (x, ()))
                  (fun vars => vars.toNat < 2 ^ 31) ?_ ?_
                · rintro _ vars hvars_lt31
                  rw [Blocks.get_here]; dsimp only
                  have hrest_p := randPh_rest_props vars hvars_lt31
                  let rest := vars &&& ~~~63#32
                  let Rloop :=
                    Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu ⋆
                    array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆
                    array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆
                    array (t := i8) (BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf)
                      ks.vals ⋆
                    kittenSimRest E (L.kPtr h.scratch_buf) ks ⋆ R
                  let FlInv : List (BitVec 32) → Mem 64 → Prop := fun fls ml =>
                    fls.length = ks.max_v.toNat ∧
                    KittenInv L P { ks with flags := fls } ∧
                    kittenTailEq L ks { ks with flags := fls } ∧
                    (array (t := i32)
                      (BitVec.ofNat 64 (E.oFlags * 4) + L.kPtr h.scratch_buf) fls ⋆
                      Rloop) ml
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_loop_inv (ts := [i64, i32])
                        (fun (_rng, i, ()) ml =>
                          i.toNat ≤ rest.toNat ∧ i.toNat % 64 = 0 ∧ ∃ fls, FlInv fls ml)
                        (fun (_, i, ()) _ => rest.toNat - i.toNat) ?_ ?_
                      · intro _ hJ
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine ⟨Nat.zero_le _, rfl, ks.flags, hfl_len, ?_, ?_, ?_⟩
                            · rw [randPh_with_flags_eq ks]; exact hinv
                            · rw [randPh_with_flags_eq ks]; exact randPh_tailEq_refl L ks
                            · rw [hfl_addr, hvl_addr] at hm
                              exact sep_cast hm (by dsimp only [Rloop]; ac_rfl)
                      · rintro _ ⟨rng, i, ⟨⟩⟩ ml ⟨hi_le, hi_mod, fls, hfl_inv⟩ hJ
                        rw [Blocks.get_here]; dsimp only
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hi_lt_rest : i.toNat < rest.toNat := by
                                have hne : i ≠ rest := by assumption
                                have : i.toNat ≠ rest.toNat :=
                                  fun h => hne (BitVec.eq_of_toNat_eq h)
                                omega
                              have hi64_le : i.toNat + 64 ≤ rest.toNat := by
                                have hrmod : rest.toNat % 64 = 0 := hrest_p.2; omega
                              refine wp_loop_inv (ts := [i32])
                                (fun (a, ()) mA => a.toNat ≤ 8 ∧ ∃ flsA, FlInv flsA mA)
                                (fun (a, ()) _ => 8 - a.toNat) ?_ ?_
                              · intro _ hJA
                                sym =>
                                  fsteps_nogrp
                                  ftactic => exact ⟨fls, hfl_inv⟩
                              · rintro _ ⟨a, ⟨⟩⟩ mA ⟨ha_le, flsA, hflA_inv⟩ hJA
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have ha_lt : a.toNat < 8 := by assumption
                                      refine wp_loop_inv (ts := [i32])
                                        (fun (b, ()) mB => b.toNat ≤ 8 ∧ ∃ flsB, FlInv flsB mB)
                                        (fun (b, ()) _ => 8 - b.toNat) ?_ ?_
                                      · intro _ hJB
                                        sym =>
                                          fsteps_nogrp
                                          ftactic => exact ⟨flsA, hflA_inv⟩
                                      · rintro _ ⟨b, ⟨⟩⟩ mB
                                          ⟨hb_le, flsB, hflB_len, hinvB, htlB, hmB⟩ hJB
                                        rw [Blocks.get_here]; dsimp only
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hb_lt : b.toNat < 8 := by assumption
                                              have hb1 : (b + 1).toNat = b.toNat + 1 := by grind
                                              refine wp_join_state (fun _ : List (BitVec 32) => ())
                                                FlInv
                                                (fun _ flsB' mB' hflB' => by
                                                  rw [Blocks.get_here]
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic => rw [hb1]; omega
                                                    · ftactic => exact ⟨by omega, flsB', hflB'⟩)
                                                (fun Jif hJif => by
                                                  sym =>
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        let vi := i + (a <<< (3 : Nat)) + b
                                                        have hvi_eq :
                                                            vi.toNat =
                                                              i.toNat + 8 * a.toNat + b.toNat := by
                                                          dsimp only [vi]; have := hrest_p.1; grind
                                                        have hvi_lt : vi.toNat < ks.nv.toNat := by
                                                          dsimp only [vi]; grind
                                                        have hvi_fl :
                                                            (vi.setWidth 64).toNat <
                                                              flsB.length := by
                                                          rw [hflB_len]; dsimp only [vi]; grind
                                                        sym =>
                                                          fsteps_nogrp
                                                          ftactic =>
                                                            rename_i _ fls' hfls_eq _ hm_next
                                                            let bit32 :=
                                                              BitVec.setWidth 32
                                                                ((rng >>>
                                                                  ((BitVec.setWidth 64
                                                                    (b <<< (3 : Nat) + a)).toNat %
                                                                    64)) &&& 1#64)
                                                            have hbit_and :
                                                                bit32 &&& 1#32 = bit32 :=
                                                              randPh_bit_and1_64 _
                                                            obtain ⟨hl', hi', ht'⟩ :=
                                                              randPh_step_flag hflB_len hknv_mv
                                                                hinvB htlB hvi_lt hbit_and
                                                            have hvi_flB :
                                                                vi.toNat < flsB.length := by
                                                              rw [hflB_len]; dsimp only [vi]; grind
                                                            have hfls_eq' : fls' = flsB.set vi.toNat
                                                                ((flsB[vi.toNat]'hvi_flB &&&
                                                                  ~~~1#32) ||| bit32) := by
                                                              rw [hfls_eq]
                                                              exact randPh_set_congr flsB bit32
                                                                (by omega) hvi_flB hvi_eq.symm
                                                            exact hJif fls' _
                                                              ⟨by rw [hfls_eq']; exact hl',
                                                               by rw [hfls_eq']; exact hi',
                                                               by rw [hfls_eq']; exact ht',
                                                               sep_cast hm_next (by ac_rfl)⟩
                                                    · ftactic =>
                                                        exact hJif flsB mB
                                                          ⟨hflB_len, hinvB, htlB, hmB⟩)
                                          · ftactic =>
                                              have ha1 : (a + 1).toNat = a.toNat + 1 := by grind
                                              rw [ha1]; omega
                                          · ftactic =>
                                              have ha1 : (a + 1).toNat = a.toNat + 1 := by grind
                                              exact ⟨by omega, flsB, hflB_len, hinvB, htlB, hmB⟩
                                  · ftactic =>
                                      have hi64 : (i + 64).toNat = i.toNat + 64 := by
                                        have := hrest_p.1; grind
                                      rw [hi64]; omega
                                  · ftactic =>
                                      have hi64 : (i + 64).toNat = i.toNat + 64 := by
                                        have := hrest_p.1; grind
                                      exact ⟨by omega, by omega, flsA, hflA_inv⟩
                          · ftactic =>
                              have hi_eq_rest : i = rest := by assumption
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  refine wp_loop_inv (ts := [i32, i32])
                                    (fun (iT, _sh, ()) mT =>
                                      iT.toNat ≤ vars.toNat ∧ ∃ flsT, FlInv flsT mT)
                                    (fun (iT, _, ()) _ => vars.toNat - iT.toNat) ?_ ?_
                                  · intro _ hJT
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact ⟨by rw [hi_eq_rest]; exact hrest_p.1, fls, hfl_inv⟩
                                  · rintro _ ⟨iT, sh, ⟨⟩⟩ mT ⟨hiT_le, flsT, hflT_len, hinvT, htlT,
                                      hmT⟩ hJT
                                    rw [Blocks.get_here]; dsimp only
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hiT_lt : iT.toNat < vars.toNat := by
                                            have hne : iT ≠ vars := by assumption
                                            have : iT.toNat ≠ vars.toNat :=
                                              fun h => hne (BitVec.eq_of_toNat_eq h)
                                            omega
                                          have hiT1 : (iT + 1).toNat = iT.toNat + 1 := by grind
                                          refine wp_join_state (fun _ : List (BitVec 32) => ())
                                            FlInv
                                            (fun _ flsT' mT' hflT' => by
                                              rw [Blocks.get_here]
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic => rw [hiT1]; omega
                                                · ftactic => exact ⟨by omega, flsT', hflT'⟩)
                                            (fun Jif hJif => by
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hiT_knv : iT.toNat < ks.nv.toNat := by
                                                      grind
                                                    have hiT_fl :
                                                        (iT.setWidth 64).toNat < flsT.length := by
                                                      rw [hflT_len]; grind
                                                    sym =>
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        rename_i _ fls' hfls_eq _ hm_next
                                                        let bit32 :=
                                                          BitVec.setWidth 32
                                                            ((rng >>>
                                                              ((BitVec.setWidth 64 sh).toNat % 64))
                                                              &&& 1#64)
                                                        have hbit_and : bit32 &&& 1#32 = bit32 :=
                                                          randPh_bit_and1_64 _
                                                        obtain ⟨hl', hi', ht'⟩ :=
                                                          randPh_step_flag hflT_len hknv_mv
                                                            hinvT htlT hiT_knv hbit_and
                                                        have hfls_eq' : fls' = flsT.set iT.toNat
                                                            ((flsT[iT.toNat]'(by omega) &&&
                                                              ~~~1#32) ||| bit32) := hfls_eq
                                                        exact hJif fls' _
                                                          ⟨by rw [hfls_eq']; exact hl',
                                                           by rw [hfls_eq']; exact hi',
                                                           by rw [hfls_eq']; exact ht',
                                                           sep_cast hm_next (by ac_rfl)⟩
                                                · ftactic =>
                                                    exact hJif flsT mT
                                                      ⟨hflT_len, hinvT, htlT, hmT⟩)
                                      · ftactic =>
                                          dsimp only [Rloop] at hmT
                                          have h19_inb :
                                              (19 : Nat) < (kittenHdrWords ks).length := by
                                            omega
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              rename_i _ gu1_a hgu1_a _ _ _ gu1_b hgu1_b _ _
                                                m_end hdr1 hhdr1 _ hm_end
                                              let ks1 : KittenState :=
                                                { ks with flags := flsT, phase := 0#32 }
                                              let gu1 := (gu.set 2 (rng.setWidth 32)).set 3
                                                ((rng >>> (32 : Nat)).setWidth 32)
                                              have hks1_hdr :
                                                  (kittenHdrWords ks).set 19 0#32 =
                                                    kittenHdrWords ks1 :=
                                                sim_hdr_set_phase ks 0#32
                                              have hgu_eq : gu1_b = gu1 := by
                                                rw [hgu1_b, hgu1_a]
                                              have hhdr_eq : hdr1 = kittenHdrWords ks1 := by
                                                rw [hhdr1, hks1_hdr]
                                              rw [hgu_eq, hhdr_eq] at hm_end
                                              have hm1 : (Eq (h.At hp) ⋆
                                                  array (t := i32) h.glue_used gu1 ⋆
                                                  array (t := i32) h.scratch_buf
                                                    (scr.take L.k6Base) ⋆
                                                  kittenMem E (L.kPtr h.scratch_buf) ks1 ⋆ R)
                                                  m_end := by
                                                rw [kittenMem_eq_sim]
                                                dsimp only [FullHdr.At] at hm_end ⊢
                                                have hfl1 : ks1.flags = flsT := rfl
                                                have hvs1 : ks1.vals = ks.vals := rfl
                                                have hsr1 : kittenSimRest E (L.kPtr h.scratch_buf)
                                                    ks1 =
                                                    kittenSimRest E (L.kPtr h.scratch_buf) ks := rfl
                                                rw [hfl1, hvs1, hsr1, hfl_addr, hvl_addr]
                                                have hmove :
                                                    (Eq (h.toBytes.At hp) ⋆
                                                      array (t := i32) h.glue_used gu1 ⋆
                                                      array (t := i32) h.scratch_buf
                                                        (scr.take L.k6Base) ⋆
                                                      array (t := i32) (L.kPtr h.scratch_buf)
                                                        (kittenHdrWords ks1) ⋆
                                                      array (t := i32)
                                                        (BitVec.ofNat 64 (E.oFlags * 4) +
                                                          L.kPtr h.scratch_buf) flsT) =
                                                    (array (t := i32)
                                                        (BitVec.ofNat 64 (E.oFlags * 4) +
                                                          L.kPtr h.scratch_buf) flsT ⋆
                                                      Eq (h.toBytes.At hp) ⋆
                                                      array (t := i32) h.glue_used gu1 ⋆
                                                      array (t := i32) h.scratch_buf
                                                        (scr.take L.k6Base) ⋆
                                                      array (t := i32) (L.kPtr h.scratch_buf)
                                                        (kittenHdrWords ks1)) := by ac_rfl
                                                refine sep_cast hm_end ?_
                                                simp only [← sep_assoc]
                                                rw [hmove]
                                              have hsh1 : ks1.ShapesOk E :=
                                                { hsh_ks with
                                                  flags_len := by
                                                    dsimp only [ks1]; rw [hflT_len, ← hE_eff] }
                                              have hinv1 : KittenInv L P ks1 :=
                                                kittenInv_set_phase 0#32 hinvT
                                              have htl1 : kittenTailEq L ks ks1 :=
                                                randPh_tailEq_trans htlT
                                                  (kittenTailEq_set_phase _ 0#32)
                                              have hj := sim_join_scratch
                                                (R0 := Eq (h.At hp) ⋆
                                                  array (t := i32) h.glue_used gu1 ⋆ R)
                                                hL_scr hscr_len hE
                                                (kittenSubOf_cap L ks.max_v.toNat) hsh1 hE_mv
                                                (sep_cast hm1 (by ac_rfl))
                                              dsimp only at hj
                                              rcases hj with ⟨hscr1_len, hpre1, hof1, hm_arr⟩
                                              have hgu1_other : ∀ i < 64, i ≠ 2 → i ≠ 3 →
                                                  gu1[i]? = gu[i]? := fun i _ h2 h3 => by
                                                dsimp only [gu1]
                                                rw [List.getElem?_set_ne (Ne.symm h3),
                                                  List.getElem?_set_ne (Ne.symm h2)]
                                              refine hQ gu1 (scr.take L.k6Base ++ kittenToSlab ks1)
                                                _ (by dsimp only [gu1]; simp [hgu_len]) hscr1_len
                                                hgu1_other hpre1 ?_ ?_ ?_ ?_ ?_ ?_
                                                (sep_cast hm_arr (by ac_rfl))
                                              · rw [hof1]; exact hinv1
                                              · rw [hof1, ← hks]
                                              · rw [hof1, ← hks]; exact htl1
                                              · rw [hof1, ← hks]
                                              · rw [hof1, ← hks]; rfl
                                              · rw [hof1, ← hks]
                · intro _ hJv
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        change ks.nv.toNat < 2 ^ 31; omega
                    · ftactic =>
                        have hshr : (gu[4]'(by omega) >>> (1 : Nat)).toNat < 2 ^ 31 := by bv_omega
                        exact hshr

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
