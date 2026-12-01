/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Kitten
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_assign
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Views
public import LeanQbe.T.Examples.Kissat.Proofs.Kitten.K1Ptrs
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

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

/-- FrameCalc `Func.wp` proof for `kitten_assign`. -/
public theorem kitten_assign_wp (Γ : Env) :
    ∀ args m Q X, kittenAssignSpec args m Q X →
      Func.wp Γ kitten_assign_body args m Q X := by
  rintro ⟨kPtr, lit, rsn, ⟨⟩⟩ m Q X ⟨E, ks, R, hE, hsh, hmv, hlit, hte, hm, hQ⟩
  have hev := kittenSub_effV_bounds hE
  have hkh : (kittenHdrWords ks).length = 32 := kittenHdrWords_length hsh.hdrTail_len
  have h21 : (kittenHdrWords ks)[84 / 4]'(by omega) = E.mv32 := by rw [← hmv]; rfl
  have h4 : (kittenHdrWords ks)[16 / 4]'(by omega) = ks.trl_end := rfl
  have h2 : (kittenHdrWords ks)[8 / 4]'(by omega) = ks.lvl := rfl
  have hv := k1_bv32_div2_lt hlit
  have hnl := k1_bv32_xor1_lt hlit
  have hne_nl : lit.toNat ≠ (lit ^^^ 1#32).toNat := by
    rw [k1_bv32_xor_1]
    have h := k1_nat_xor1_cases lit.toNat
    rcases h with ⟨_, h0⟩ | ⟨_, h1⟩ <;> (change lit.toNat ≠ lit.toNat ^^^ 1; omega)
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
  simp only [kittenMem_eq_assign, sep_assoc] at hm
  sym =>
    fsteps_nogrp
    ftactic => simp only [h21, h4, hptr_rsn, hptr_trl, hptr_vals]
    fsteps_nogrp
    ftactic => rw [h2, hptr_lvl']
    fsteps_nogrp
    ftactic =>
      rename_i
        m5 pva pva_h hpva hm_va
        m4 pvb pvb_h hpvb hm_vb
        m3 plvl plvl_h hplvl hm_vl
        m2 prsn prsn_h hprsn hm_rs
        m1 ptr ptr_h hptr hm_tr
        m0 phdr phdr_h hphdr hm5
      clear hm_va hm_vb hm_vl hm_rs hm_tr hpva hpvb hplvl hprsn hptr hphdr
      clear_value m5 m4 m3 m2 m1 m0
      clear m5 m4 m3 m2 m1
      subst phdr ptr prsn plvl pvb pva
      let unass' : BitVec 32 := if ks.unass.toNat > 0 then ks.unass - 1#32 else ks.unass
      let ks0 : KittenState :=
        { ks with
          vals := (ks.vals.set lit.toNat 1#8).set (lit ^^^ 1#32).toNat 2#8
          lvlArr := ks.lvlArr.set (lit >>> 1).toNat ks.lvl
          rsn := ks.rsn.set (lit >>> 1).toNat rsn
          trl := ks.trl.set ks.trl_end.toNat lit
          trl_end := ks.trl_end + 1#32 }
      let ksU : KittenState := { ks0 with unass := unass' }
      have hkh0 : (kittenHdrWords ks0).length = 32 := kittenHdrWords_length hsh.hdrTail_len
      have hkhU : (kittenHdrWords ksU).length = 32 := kittenHdrWords_length hsh.hdrTail_len
      have h5_0 : (kittenHdrWords ks0)[20 / 4]'(by omega) = ks.unass := rfl
      have hm0' : (array (t := i32) kPtr (kittenHdrWords ks0) ⋆
          (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks0.lvlArr ⋆
            (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks0.rsn ⋆
              (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks0.trl ⋆
                (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                  (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks0.vals ⋆
                    (kittenAssignRest E kPtr ks ⋆ R))))))) m0 := hm5
      clear hm5
      have hfl_v_eq : (ks.flags[(lit >>> 1).toNat]'(by omega)) =
          ks.flags[(lit >>> 1).toNat]?.getD 0#32 := by
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      let fl := ks.flags[(lit >>> 1).toNat]?.getD 0#32
      let fl' := if (lit &&& 1#32) ≠ 0#32 then fl ||| 1#32 else fl &&& ~~~1#32
      refine wp_join0 (fun m1 =>
        (array (t := i32) kPtr (kittenHdrWords ksU) ⋆
         (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oLvl)) ks0.lvlArr ⋆
           (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oRsn)) ks0.rsn ⋆
             (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oTrl)) ks0.trl ⋆
               (array (t := i32) (kPtr + BitVec.ofNat 64 (4 * E.oFlags)) ks.flags ⋆
                 (array (t := i8) (kPtr + BitVec.ofNat 64 (4 * E.oVals)) ks0.vals ⋆
                   (kittenAssignRest E kPtr ks ⋆ R))))))) m1) ?_ ?_
      · intro J1 m1 hm1
        rw [hptr_fl]
        sym =>
          fsteps_nogrp
          ftactic =>
            refine k1_wp_val_group (fl', ()) ?_ ?_
            · intro J2
              rw [Blocks.get_here]
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i _ pfl pfl_h _ hm'
                  have hfl_eq : pfl = (kittenAssignStep ks lit rsn).flags := by
                    rw [pfl_h]; rfl
                  have hhdr_step : kittenHdrWords (kittenAssignStep ks lit rsn) =
                      kittenHdrWords ksU := rfl
                  have hrest_eq : kittenAssignRest E kPtr (kittenAssignStep ks lit rsn) =
                      kittenAssignRest E kPtr ks := rfl
                  have hvl_step : (kittenAssignStep ks lit rsn).vals = ks0.vals := rfl
                  have hlv_step : (kittenAssignStep ks lit rsn).lvlArr = ks0.lvlArr := rfl
                  have hrs_step : (kittenAssignStep ks lit rsn).rsn = ks0.rsn := rfl
                  have htr_step : (kittenAssignStep ks lit rsn).trl = ks0.trl := rfl
                  simp only [kittenMem_eq_assign, sep_assoc, hhdr_step, hlv_step, hrs_step,
                    htr_step, ← hfl_eq, hvl_step, hrest_eq]
                  exact hm'
            · intro J2 hJ2
              t_wp_unfold
              by_cases hcond : (lit &&& (1 : BitVec 32)) ≠ 0
              · have hfl_true : (ks.flags[(lit >>> 1).toNat]'(by omega)) ||| 1 = fl' := by
                  dsimp only [fl', fl]; rw [← hfl_v_eq]
                  have hne : (lit &&& 1#32) ≠ 0#32 := hcond
                  simp only [hne]; rfl
                refine ⟨fun _ => by rw [hfl_true]; exact hJ2, fun hc => ?_⟩
                exfalso; exact hcond hc
              · have hfl_false : (ks.flags[(lit >>> 1).toNat]'(by omega)) &&& ~~~1 = fl' := by
                  dsimp only [fl', fl]; rw [← hfl_v_eq]
                  have heq : ¬ ((lit &&& 1#32) ≠ 0#32) := hcond
                  simp only [heq]; rfl
                refine ⟨fun hc => ?_, fun _ => by rw [hfl_false]; exact hJ2⟩
                exfalso; exact hcond hc
      · intro J1 hJ1
        sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i _ pk5 pk5_h _ hm'
              have hu : ks.unass.toNat > 0 := by
                have hlt : (0 : BitVec 32).toNat < (kittenHdrWords ks0)[20 / 4].toNat := by
                  assumption
                rw [h5_0] at hlt; exact hlt
              have hu_eq : unass' = ks.unass - 1#32 := by
                dsimp only [unass']; simp only [hu, ↓reduceIte]
              have hpk5 : pk5 = kittenHdrWords ksU := by
                rw [pk5_h]
                have h5u : (kittenHdrWords ks0)[20 / 4]'(by omega) = ks.unass := rfl
                change (kittenHdrWords ks0).set (20 / 4) ((kittenHdrWords ks0)[20 / 4]'(by omega) -
                    1#32) = kittenHdrWords ksU
                rw [h5u]; dsimp only [ksU]; rw [hu_eq]; rfl
              rw [hpk5] at hm'
              exact hm'
          · ftactic =>
              have hu : ¬ (ks.unass.toNat > 0) := by
                have hlt : ¬ (0 : BitVec 32).toNat < (kittenHdrWords ks0)[20 / 4].toNat := by
                  assumption
                rw [h5_0] at hlt; exact hlt
              have hu_eq : unass' = ks.unass := by
                dsimp only [unass']; simp only [hu, ↓reduceIte]
              have hpk_u : kittenHdrWords ks0 = kittenHdrWords ksU := by
                dsimp only [ksU]; rw [hu_eq]
              rw [hpk_u] at hm0'
              exact hm0'

end LeanQbe.T.Examples.Kissat.Proofs.Kitten