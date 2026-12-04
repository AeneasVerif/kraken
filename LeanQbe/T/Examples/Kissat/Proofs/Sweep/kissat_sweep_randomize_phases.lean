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
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
import LeanQbe.T.Examples.Kissat.Proofs.Sweep.SimHelpers
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas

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

private theorem randPh_simRest_upd (E : KittenSub) (kPtr : BitVec 64) (ks : KittenState)
    (fls : List (BitVec 32)) (ht : List (BitVec 32)) (ph : BitVec 32) :
    kittenSimRest E kPtr { ks with flags := fls, hdrTail := ht, phase := ph } =
      kittenSimRest E kPtr ks := rfl

private theorem randPh_with_flags_eq (ks : KittenState) :
    { ks with flags := ks.flags } = ks := by
  cases ks; rfl

private theorem randPh_tailEq_refl (L : KittenLayout) (ks : KittenState) :
    kittenTailEq L ks ks :=
  ⟨rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem randPh_tailEq_trans {L : KittenLayout} {ks0 ks1 ks2 : KittenState}
    (h01 : kittenTailEq L ks0 ks1) (h12 : kittenTailEq L ks1 ks2) :
    kittenTailEq L ks0 ks2 :=
  ⟨h12.1.trans h01.1, h12.2.1.trans h01.2.1, fun v hv1 hv2 => by
    have a := h01.2.2 v hv1 hv2
    have b := h12.2.2 v (h01.1 ▸ hv1) (h01.2.1 ▸ hv2)
    exact ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1,
      b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.1.trans a.2.2.2.2.1,
      b.2.2.2.2.2.1.trans a.2.2.2.2.2.1, b.2.2.2.2.2.2.trans a.2.2.2.2.2.2⟩⟩

/-- FrameCalc WP soundness proof for `kissat_sweep_randomize_phases`. -/
public theorem kissat_sweep_randomize_phases_wp (Γ : Env)
    (hMaxV : Γ.Has "kitten_max_vars" kittenMaxVarsSpec) :
    ∀ args m Q X, sweepRandPhasesSpec args m Q X →
      Func.wp Γ kissat_sweep_randomize_phases_body args m Q X := by
  rintro ⟨hp, nv, ⟨⟩⟩ m Q X ⟨h, scr, P, R, hcap_lt, hscr_len, hinv, hnv, hm, hQ⟩
  let L := kittenLayoutOfCap h.scratch_cap.toNat
  obtain ⟨ks, hks⟩ : ∃ ks, ks = kittenStateOfScratch L scr := ⟨_, rfl⟩
  rw [← hks] at hinv hnv
  have hmin_scr : kittenMinScr ≤ h.scratch_cap.toNat := sim_minScr_of_kInv (hks ▸ hinv)
  have hmaxV_pos : 0 < kittenMaxVars h.scratch_cap.toNat := by
    have := (kittenMaxVars_bounds hmin_scr).1; omega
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
            exact hQ scr m hscr_len (fun _ _ => rfl) (hks ▸ hinv) (hks ▸ hnv)
              (hks ▸ randPh_tailEq_refl L ks) rfl rfl rfl hm
        · ftactic =>
            exact hQ scr m hscr_len (fun _ _ => rfl) (hks ▸ hinv) (hks ▸ hnv)
              (hks ▸ randPh_tailEq_refl L ks) rfl rfl rfl hm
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
            have hflags_ptr := k1_ptr_flags (L.kPtr h.scratch_buf) hE
            have hfl_addr :
                L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oFlags) =
                  BitVec.ofNat 64 (E.oFlags * 4) + L.kPtr h.scratch_buf := by grind
            have hvl_addr :
                L.kPtr h.scratch_buf + BitVec.ofNat 64 (4 * E.oVals) =
                  BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf := by grind
            have hdrop : (scr.drop L.k6Base).length = E.cap.slabLen := by
              rw [List.length_drop, hscr_L, kittenSubOf_cap L ks.max_v.toNat]
              unfold KittenLayout.scrLen KittenLayout.slabLen; omega
            have hsh_ks : ks.ShapesOk E := hinv.shapes
            have hkh_len : (kittenHdrWords ks).length = 32 :=
              kittenHdrWords_length hsh_ks.hdrTail_len
            have hnv_le_mv : nv.toNat ≤ ks.max_v.toNat := by
              rw [← hnv, ← hE_eff]; exact hinv.clauses.nv_le
            have hfl_len : ks.flags.length = ks.max_v.toNat := by
              rw [hsh_ks.flags_len, hE_eff]
            have hfl_ptr_simp : L.kPtr h.scratch_buf +
                BitVec.setWidth 64 ((32 : BitVec 32) + (6 : BitVec 32) * E.mv32) * 4 =
                BitVec.ofNat 64 (E.oFlags * 4) + L.kPtr h.scratch_buf := by
              rw [hflags_ptr, hfl_addr]
            rw [hmv_eq, hkPtr]
            sym =>
              fsteps_nogrp
              ftactic =>
                refine wp_join_state_pure (α := BitVec 32) (fun r => (r, ()))
                  (fun _ => True) ?_ ?_
                · rintro J rs0 -
                  rw [Blocks.get_here]; dsimp only
                  let Rloop :=
                    Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆
                    array (t := i32) (L.kPtr h.scratch_buf) (kittenHdrWords ks) ⋆
                    array (t := i8) (BitVec.ofNat 64 (E.oVals * 4) + L.kPtr h.scratch_buf)
                      ks.vals ⋆
                    kittenSimRest E (L.kPtr h.scratch_buf) ks ⋆ R
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine wp_loop_inv (ts := [i32, i64, i32])
                        (fun (rs, _rbits, i, ()) ml => i.toNat ≤ nv.toNat ∧
                          ∃ fls : List (BitVec 32), fls.length = ks.flags.length ∧
                            KittenInv L P { ks with flags := fls } ∧
                            kittenTailEq L ks { ks with flags := fls } ∧
                            (array (t := i32)
                              (BitVec.ofNat 64 (E.oFlags * 4) + L.kPtr h.scratch_buf) fls ⋆
                              Rloop) ml)
                        (fun (_, _, i, ()) _ => nv.toNat - i.toNat) ?_ ?_
                      · intro _ hJ
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            refine ⟨Nat.zero_le _, ks.flags, rfl, ?_, ?_, ?_⟩
                            · rw [randPh_with_flags_eq ks]; exact hinv
                            · rw [randPh_with_flags_eq ks]; exact randPh_tailEq_refl L ks
                            · rw [hfl_addr, hvl_addr] at hm
                              exact sep_cast hm (by dsimp only [Rloop]; ac_rfl)
                      · rintro _ ⟨rs, rbits, i, ⟨⟩⟩ ml
                          ⟨hi_le, fls, hflL, hinv1, htl1, hml⟩ hJ
                        rw [Blocks.get_here]; dsimp only
                        dsimp only [Rloop] at hml
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              refine wp_join_state_pure (α := BitVec 32 × BitVec 64)
                                (fun (r, b) => (r, b, ())) (fun _ => True) ?_ ?_
                              · rintro J2 ⟨rs', rbits'⟩ -
                                rw [Blocks.get_here]; dsimp only
                                have hi_lt : i.toNat < nv.toNat := by assumption
                                have hi_fls : (i.setWidth 64).toNat < fls.length := by
                                  rw [hflL, hfl_len]; grind
                                have hi1 : (i + 1).toNat = i.toNat + 1 := by grind
                                have hks1_nv : ({ ks with flags := fls }).nv = nv := hnv
                                have h21_idx : (kittenHdrWords ks)[21]'(by
                                    rw [kittenHdrWords_length hsh_ks.hdrTail_len]; omega) =
                                    E.mv32 := hE_mv
                                rw [h21_idx, hfl_ptr_simp]
                                sym =>
                                  fsteps
                                  · ftactic => rw [hi1]; omega
                                  · ftactic =>
                                      rename_i _ fls' hfls_eq hfls' hm_next
                                      have hinv2 :=
                                        kittenInv_set_flags_bit0 (i := i.toNat)
                                          (by dsimp only; omega)
                                          (rbits'.setWidth 32) hinv1
                                      have htl2 :=
                                        kittenTailEq_set_flags (L := L)
                                          (ks := { ks with flags := fls })
                                          (i := i.toNat) (by rw [hks1_nv]; exact hi_lt)
                                          ((fls[(i.setWidth 64).toNat]'hi_fls &&& ~~~1#32) |||
                                            (rbits'.setWidth 32 &&& 1#32))
                                      have hfls_set :
                                          fls' = fls.set i.toNat
                                            ((fls[i.toNat]'(by rw [hflL, hfl_len]; omega) &&&
                                              ~~~1#32) |||
                                              (rbits'.setWidth 32 &&& 1#32)) := by
                                        simpa [BitVec.toNat_setWidth] using hfls_eq
                                      have hinv2' : KittenInv L P { ks with flags := fls' } := by
                                        rw [hfls_set]
                                        simpa [BitVec.toNat_setWidth, List.getElem?_eq_getElem,
                                          show i.toNat < fls.length by rw [hflL, hfl_len]; omega]
                                          using hinv2
                                      have htl2' :
                                          kittenTailEq L ks { ks with flags := fls' } := by
                                        rw [hfls_set]
                                        exact randPh_tailEq_trans htl1 htl2
                                      dsimp only [Rloop, FullHdr.At]
                                      exact ⟨by grind, fls', hfls'.trans hflL, hinv2', htl2',
                                        sep_cast hm_next (by simp only [sep_assoc])⟩
                              · intro _ hJ2
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact hJ2 (_, _) trivial
                                  · ftactic => exact hJ2 (_, _) trivial
                                  · ftactic => exact hJ2 (_, _) trivial
                          · ftactic =>
                              have h25_inb : (25 : Nat) < (kittenHdrWords ks).length := by
                                rw [kittenHdrWords_length hsh_ks.hdrTail_len]; omega
                              have h19_inb : (19 : Nat) < (kittenHdrWords ks).length := by
                                rw [kittenHdrWords_length hsh_ks.hdrTail_len]; omega
                              have h25_inb' : (25 : Nat) <
                                  ((kittenHdrWords ks).set 25 rs).length := by
                                simp [h25_inb]
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rename_i _ pk1 hpk1 _ _ m_end pk2 hpk2 _ hm_end
                                  let ks1 : KittenState :=
                                    { ks with
                                      flags := fls
                                      hdrTail := ks.hdrTail.set 0 rs
                                      phase := (kittenHdrWords ks)[19]'h19_inb ^^^ 1#32 }
                                  have hks1_hdr :
                                      ((kittenHdrWords ks).set 25 rs).set 19
                                          ((kittenHdrWords ks)[19]'h19_inb ^^^ 1#32) =
                                        kittenHdrWords ks1 := by
                                    have h1 : (kittenHdrWords ks).set 25 rs =
                                        kittenHdrWords
                                          { ks with hdrTail := ks.hdrTail.set 0 rs } :=
                                      sim_hdr_set_rs ks rs
                                    have h2 :
                                        ((kittenHdrWords
                                          { ks with hdrTail := ks.hdrTail.set 0 rs }).set 19
                                          ((kittenHdrWords ks)[19]'h19_inb ^^^ 1#32)) =
                                        kittenHdrWords
                                          { { ks with hdrTail := ks.hdrTail.set 0 rs } with
                                            phase := (kittenHdrWords ks)[19]'h19_inb ^^^ 1#32 } :=
                                      sim_hdr_set_phase _ _
                                    rw [h1, h2]; rfl
                                  have h19_set :
                                      (pk1[19]'(by rw [hpk1]; simp [h19_inb])) =
                                        (kittenHdrWords ks)[19]'h19_inb := by
                                    simp [hpk1]
                                  have hm1 : (Eq (h.At hp) ⋆
                                      array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆
                                      kittenMem E (L.kPtr h.scratch_buf) ks1 ⋆ R) m_end := by
                                    rw [kittenMem_eq_sim]
                                    dsimp only [FullHdr.At]
                                    rw [hpk2, h19_set, hpk1, hks1_hdr] at hm_end
                                    have hfl1 : ks1.flags = fls := rfl
                                    have hvs1 : ks1.vals = ks.vals := rfl
                                    have hsr1 : kittenSimRest E (L.kPtr h.scratch_buf) ks1 =
                                        kittenSimRest E (L.kPtr h.scratch_buf) ks := rfl
                                    rw [hfl1, hvs1, hsr1, hfl_addr, hvl_addr]
                                    have hmove :
                                        (Eq (h.toBytes.At hp) ⋆
                                          array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆
                                          array (t := i32) (L.kPtr h.scratch_buf)
                                            (kittenHdrWords ks1) ⋆
                                          array (t := i32)
                                            (BitVec.ofNat 64 (E.oFlags * 4) +
                                              L.kPtr h.scratch_buf) fls) =
                                        (array (t := i32)
                                            (BitVec.ofNat 64 (E.oFlags * 4) +
                                              L.kPtr h.scratch_buf) fls ⋆
                                          Eq (h.toBytes.At hp) ⋆
                                          array (t := i32) h.scratch_buf (scr.take L.k6Base) ⋆
                                          array (t := i32) (L.kPtr h.scratch_buf)
                                            (kittenHdrWords ks1)) := by ac_rfl
                                    refine sep_cast hm_end ?_
                                    simp only [← sep_assoc]
                                    rw [hmove]
                                  have hsh1 : ks1.ShapesOk E :=
                                    { hsh_ks with
                                      flags_len := by dsimp only [ks1]; rw [hflL, hsh_ks.flags_len]
                                      hdrTail_len := by
                                        dsimp only [ks1]; simp [hsh_ks.hdrTail_len] }
                                  have hinv_rs : KittenInv L P
                                      { { ks with flags := fls } with
                                        hdrTail := ks.hdrTail.set 0 rs } :=
                                    kittenInv_set_hdrTail0 rs hinv1
                                  have hinv_f : KittenInv L P ks1 :=
                                    kittenInv_set_phase
                                      ((kittenHdrWords ks)[19]'h19_inb ^^^ 1#32) hinv_rs
                                  have htl_rs := randPh_tailEq_trans htl1
                                    (kittenTailEq_set_hdrTail0 { ks with flags := fls } rs)
                                  have htl_f : kittenTailEq L ks ks1 :=
                                    randPh_tailEq_trans htl_rs
                                      (kittenTailEq_set_phase
                                        { { ks with flags := fls } with
                                          hdrTail := ks.hdrTail.set 0 rs }
                                        ((kittenHdrWords ks)[19]'h19_inb ^^^ 1#32))
                                  have hmv1 : ks1.max_v = E.mv32 := hE_mv
                                  have hj := sim_join_scratch
                                    (R0 := Eq (h.At hp) ⋆ R)
                                    hL_scr hscr_len hE
                                    (kittenSubOf_cap L ks.max_v.toNat) hsh1 hmv1
                                    (sep_cast hm1 (by ac_rfl))
                                  dsimp only at hj
                                  rcases hj with ⟨hscr'_len, hpre, hof, hm_arr⟩
                                  refine hQ (scr.take L.k6Base ++ kittenToSlab ks1) m_end
                                    hscr'_len hpre ?_ ?_ ?_ ?_ ?_ ?_
                                    (sep_cast hm_arr (by ac_rfl))
                                  · rw [hof]; exact hinv_f
                                  · rw [hof]; exact hnv
                                  · rw [hof, ← hks]; exact htl_f
                                  · rw [hof, ← hks]
                                  · rw [hof, ← hks]; rfl
                                  · rw [hof, ← hks]
                · intro _ hJ
                  sym =>
                    fsteps_nogrp
                    · ftactic => trivial
                    · ftactic => trivial

end LeanQbe.T.Examples.Kissat.Proofs.Sweep
