/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Src.Arena
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Arena.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Soundness Proof for `kissat_arena_next` (`Proofs.Arena.kissat_arena_next`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Arena

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Src.Arena

/-- WP soundness proof for `kissat_arena_next` against `arenaNextSpec`. -/
public theorem kissat_arena_next_wp (Γ : Env) :
    ∀ a m Q X, arenaNextSpec a m Q X →
      Func.wp Γ kissat_arena_next_body a m Q X := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X ⟨h, ar, R, hok, hm, hQ⟩
  have hle : h.arena_len.toNat ≤ h.arena_cap.toNat := hok.len_le
  have hcap : ar.length = h.arena_cap.toNat := hok.cap
  have hcap_lt : h.arena_cap.toNat < 2 ^ 62 := hok.cap_lt
  have hcref_lt : cref.toNat < 2 ^ 32 := cref.isLt
  have hidx2 : ((BitVec.setWidth 64 cref + 2#64) * 4#64).toNat / 4 = cref.toNat + 2 := by
    grind (instances := 0)
  unfold Func.wp kissat_arena_next_body
  sym =>
    fsteps
    · ftactic =>
        have hgt : cref.toNat + 3 > h.arena_len.toNat := by grind (instances := 0)
        have hnxt : arenaNextOff ar h.arena_len.toNat cref.toNat = h.arena_len.toNat := by
          unfold arenaNextOff; simp [hgt]
        rw [hnxt] at hQ
        simpa [BitVec.setWidth_eq, BitVec.ofNat_toNat] using hQ
    · ftactic =>
        have hle1 : ¬ (cref.toNat + 3 > h.arena_len.toNat) := by grind (instances := 0)
        have hcr2_lt : cref.toNat + 2 < ar.length := by omega
        have hsz_eq :
            (ar[cref.toNat + 2]?.getD 0#32).toNat = (ar[cref.toNat + 2]'hcr2_lt).toNat := by
          rw [List.getElem?_eq_getElem hcr2_lt, Option.getD_some]
        have hp_gt :
            cref.toNat + 3 + (ar[cref.toNat + 2]?.getD 0#32).toNat > h.arena_len.toNat := by
          rw [hsz_eq]; grind (instances := 0)
        have hnxt : arenaNextOff ar h.arena_len.toNat cref.toNat = h.arena_len.toNat := by
          unfold arenaNextOff; simp [hle1, hp_gt]
        rw [hnxt] at hQ
        simpa [BitVec.setWidth_eq, BitVec.ofNat_toNat] using hQ
    · ftactic =>
        have hle1 : ¬ (cref.toNat + 3 > h.arena_len.toNat) := by grind (instances := 0)
        have hcr2_lt : cref.toNat + 2 < ar.length := by omega
        have hsz_eq :
            (ar[cref.toNat + 2]?.getD 0#32).toNat = (ar[cref.toNat + 2]'hcr2_lt).toNat := by
          rw [List.getElem?_eq_getElem hcr2_lt, Option.getD_some]
        have hle2 :
            ¬ (cref.toNat + 3 + (ar[cref.toNat + 2]'hcr2_lt).toNat > h.arena_len.toNat) := by
          grind (instances := 0)
        have hshrk : (ar[cref.toNat]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32 := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          assumption
        let p0 := cref.toNat + 3 + (ar[cref.toNat + 2]'hcr2_lt).toNat
        have hp0_eq : p0 = cref.toNat + 3 + (ar[cref.toNat + 2]?.getD 0#32).toNat :=
          congrArg (cref.toNat + 3 + ·) hsz_eq.symm
        have hnxt0 := arenaNextOff_ge_skip hle1 p0 hp0_eq (by simpa [p0] using hle2) hshrk
        refine wp_loop_inv (ts := [i64])
          (fun (t, ()) mL =>
            p0 ≤ t.toNat ∧ t.toNat ≤ h.arena_len.toNat ∧
            arenaNextOff ar h.arena_len.toNat cref.toNat =
              arenaSkipShrk ar h.arena_len.toNat t.toNat (h.arena_len.toNat - t.toNat) ∧
            mL = m)
          (fun (t, ()) _ => h.arena_len.toNat - t.toNat)
          (fun J hLoop => ?_)
          (fun J (t, ()) mL ⟨hp0_le, ht_le, hskip_eq, hm_eq⟩ hLoop => ?_)
        · sym =>
            fsteps
            ftactic =>
              have htp0 :
                  (BitVec.setWidth 64 cref + (3 : BitVec 64) +
                    BitVec.setWidth 64
                      ar[((BitVec.setWidth 64 cref + 2#64) * 4#64).toNat / 4]).toNat =
                    p0 := by
                grind (instances := 0)
              refine ⟨by rw [htp0]; exact Nat.le_refl _, by rw [htp0]; omega, ?_, rfl⟩
              rw [hnxt0, htp0]
        · subst hm_eq
          rw [Blocks.get_here]; dsimp only
          sym =>
            fsteps
            · ftactic => grind (instances := 0)
            · ftactic =>
                have ht_lt : t.toNat < h.arena_len.toNat := by grind (instances := 0)
                have hstep := @arenaSkipShrk_step ar h.arena_len.toNat t.toNat
                  ht_lt (by omega : 0 < h.arena_len.toNat - t.toNat)
                have hne : ar[t.toNat]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
                  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                  grind (instances := 0)
                rw [ite_eq_left hne] at hstep
                have ht1 : (t + 1).toNat = t.toNat + 1 := by grind (instances := 0)
                refine ⟨by omega, by omega, ?_, rfl⟩
                rw [hskip_eq, hstep, ht1]
            · ftactic =>
                have ht_lt : t.toNat < h.arena_len.toNat := by grind (instances := 0)
                have hstep := @arenaSkipShrk_step ar h.arena_len.toNat t.toNat
                  ht_lt (by omega : 0 < h.arena_len.toNat - t.toNat)
                have heq : ar[t.toNat]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
                  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
                  grind (instances := 0)
                rw [ite_eq_right (by simpa using heq)] at hstep
                rw [hskip_eq, hstep] at hQ
                have hsw : BitVec.setWidth 32 (t + 1) = BitVec.ofNat 32 (t.toNat + 1) := by
                  grind (instances := 0)
                rwa [hsw]
            · ftactic =>
                have ht_eq : t.toNat = h.arena_len.toNat := by grind (instances := 0)
                have hfl0 : h.arena_len.toNat - t.toNat = 0 := by omega
                rw [hskip_eq, hfl0, arenaSkipShrk, ht_eq, Nat.min_self] at hQ
                have ht_sw : BitVec.setWidth 32 t = BitVec.ofNat 32 h.arena_len.toNat := by
                  grind (instances := 0)
                rwa [ht_sw]
    · ftactic =>
        have hle1 : ¬ (cref.toNat + 3 > h.arena_len.toNat) := by grind (instances := 0)
        have hcr2_lt : cref.toNat + 2 < ar.length := by omega
        have hsz_eq :
            (ar[cref.toNat + 2]?.getD 0#32).toNat = (ar[cref.toNat + 2]'hcr2_lt).toNat := by
          rw [List.getElem?_eq_getElem hcr2_lt, Option.getD_some]
        have hle2 :
            ¬ (cref.toNat + 3 + (ar[cref.toNat + 2]'hcr2_lt).toNat > h.arena_len.toNat) := by
          grind (instances := 0)
        have hns : (ar[cref.toNat]?.getD 0#32 &&& 0x00800000#32) = 0#32 := by
          rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
          assumption
        have hnxt : arenaNextOff ar h.arena_len.toNat cref.toNat =
            cref.toNat + 3 + (ar[cref.toNat + 2]'hcr2_lt).toNat := by
          unfold arenaNextOff; simp [hle1, hsz_eq, hle2, hns]
        rw [hnxt] at hQ
        have hres :
            BitVec.setWidth 32
              (BitVec.setWidth 64 cref + (3 : BitVec 64) +
                BitVec.setWidth 64 (ar[cref.toNat + 2]'hcr2_lt)) =
              BitVec.ofNat 32 (cref.toNat + 3 + (ar[cref.toNat + 2]'hcr2_lt).toNat) := by
          grind (instances := 0)
        simp only [hidx2]
        rwa [hres]

end LeanQbe.T.Examples.Kissat.Proofs.Arena
