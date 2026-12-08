/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.Validate
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
public import LeanQbe.T.Examples.Sundance.Proofs.Check.WireView
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# FrameCalc WP Proofs: Certificate Node & Step Validators (`HelpersValidate3`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) the two `CERT`
structural loop validators in `Sundance/Check/Validate.lean`:
- `sc_validate_cert_nodes`
- `sc_validate_steps`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Check.Validate
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open scoped LeanQbe.T.FC

public section

private theorem rd32Bv64_and_65535_toNat' (bs : List UInt8) (off : Nat) :
    (rd32Bv64 bs off &&& 65535#64).toNat = (rd32Bs bs off).toUInt16.toNat := by
  rw [BitVec.toNat_and, rd32Bv64_toNat, show (65535#64 : BitVec 64).toNat = 2 ^ 16 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  exact (UInt32.toNat_toUInt16 (rd32Bs bs off)).symm

private theorem rd32Bv64_shr16_toNat' (bs : List UInt8) (off : Nat) :
    (rd32Bv64 bs off >>> (16 : BitVec 64)).toNat = ((rd32Bs bs off) >>> 16).toUInt16.toNat := by
  have hlt : (rd32Bs bs off).toNat < 2 ^ 32 := rd32Bs_toNat_lt bs off
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, rd32Bv64_toNat,
      show (16 : BitVec 64).toNat = 16 from rfl, Nat.shiftRight_eq_div_pow,
      UInt32.toNat_toUInt16, UInt32.toNat_shiftRight]
  have h1 : (rd32Bs bs off).toNat >>> ((16 : UInt32).toNat % 32) =
      (rd32Bs bs off).toNat / 2 ^ 16 := by
    rw [show (16 : UInt32).toNat % 32 = 16 by decide, Nat.shiftRight_eq_div_pow]
  rw [h1, Nat.mod_eq_of_lt (by omega)]

private theorem rd32Bs_eq_noneId_of_bv' (bs : List UInt8) (off : Nat)
    (h : rd32Bv64 bs off = 0xFFFFFFFF#64) : rd32Bs bs off = noneId := by
  have ht := congrArg BitVec.toNat h
  rw [rd32Bv64_toNat] at ht
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simpa [noneId] using ht

private theorem cn_ar_eq {bs : List UInt8} {m roff v : Nat} (hm : m = roff + 8)
    (hv : v < 2 ^ 64) (h1 : rd32Bv64 bs m >>> (16 : BitVec 64) = BitVec.ofNat 64 v) :
    ((rd32Bs bs (roff + 8)) >>> 16).toUInt16.toNat = v := by
  have h := congrArg BitVec.toNat h1
  rw [rd32Bv64_shr16_toNat', hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at h
  exact h

private theorem cn_op_eq {bs : List UInt8} {m roff v : Nat} (hm : m = roff + 8)
    (hv : v < 2 ^ 64) (h1 : rd32Bv64 bs m &&& 65535#64 = BitVec.ofNat 64 v) :
    (rd32Bs bs (roff + 8)).toUInt16.toNat = v := by
  have h := congrArg BitVec.toNat h1
  rw [rd32Bv64_and_65535_toNat', hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at h
  exact h

private theorem cn_sum_le {bs : List UInt8} {m0 m4 roff totP totPm : Nat}
    (hm0 : m0 = roff) (hm4 : m4 = roff + 4) (htot : totPm = totP) (htotLt : totP < 2 ^ 60)
    (h0 : ¬ totPm < (rd32Bv64 bs m0).toNat)
    (h1 : ¬ (2 ^ 64 - (rd32Bv64 bs m0).toNat + totPm) % 2 ^ 64 < (rd32Bv64 bs m4).toNat) :
    (rd32Bs bs roff).toNat + (rd32Bs bs (roff + 4)).toNat ≤ totP := by
  rw [htot, hm0, rd32Bv64_toNat] at h0 h1
  rw [hm4, rd32Bv64_toNat] at h1
  have hsub : (2 ^ 64 - (rd32Bs bs roff).toNat + totP) % 2 ^ 64 =
      totP - (rd32Bs bs roff).toNat := by omega
  rw [hsub] at h1; omega

private theorem cn_ar_ne {bs : List UInt8} {m roff v : Nat} (hm : m = roff + 8)
    (hv : v < 2 ^ 64) (h1 : ¬ rd32Bv64 bs m >>> (16 : BitVec 64) = BitVec.ofNat 64 v) :
    ((rd32Bs bs (roff + 8)) >>> 16).toUInt16.toNat ≠ v := by
  intro heq; apply h1; apply BitVec.eq_of_toNat_eq
  rw [rd32Bv64_shr16_toNat', hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]; exact heq

private theorem cn_op_ne {bs : List UInt8} {m roff v : Nat} (hm : m = roff + 8)
    (hv : v < 2 ^ 64) (h1 : ¬ rd32Bv64 bs m &&& 65535#64 = BitVec.ofNat 64 v) :
    (rd32Bs bs (roff + 8)).toUInt16.toNat ≠ v := by
  intro heq; apply h1; apply BitVec.eq_of_toNat_eq
  rw [rd32Bv64_and_65535_toNat', hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]; exact heq

private theorem wp_skip_join {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {J1 : Cont []} {entry : Tup Cont [[]] → Expr Val Cont rs}
    (h : ∀ (J : Cont []), (∀ xs m', J1 xs m' → J xs m') → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => .jump J1 ()) .nil) entry) m :=
  wp_join_group J1 (fun _ _ _ hj => hj) h

/-- `sc_validate_cert_nodes` satisfies `scValidateCertNodesSpec`. -/
theorem sc_validate_cert_nodes_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hOp : Γ.Has "sc_is_valid_node_op" scIsValidNodeOpSpec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hIds : Γ.Has "sc_validate_ids_lt" scValidateIdsLtSpec) :
    ∀ xs m Q X, scValidateCertNodesSpec xs m Q X →
      Func.wp Γ sc_validate_cert_nodes_body xs m Q X := by
  rintro ⟨certPtr, nPNodes, totSorts, ⟨⟩⟩ mem Q X
    ⟨certBs, R, hm, hc64, hc60, hCNx, hCPx, hCLx, hnxFit, hpxFit, hnpMax, htsMax, hQ⟩
  unfold Func.wp sc_validate_cert_nodes_body
  let ch := certHdrFromBs certBs
  have hCNx : ch.nNodesX.toNat ≤ 0x4000000 := hCNx
  have hCPx : ch.nPoolX.toNat ≤ 0x4000000 := hCPx
  have hCLx : ch.nLitX.toNat ≤ 0x4000000 := hCLx
  have hnxFit : ch.layout.nodeXOff + 16 * ch.nNodesX.toNat ≤ certBs.length := hnxFit
  have hpxFit : ch.layout.poolXOff + 4 * ch.nPoolX.toNat ≤ certBs.length := hpxFit
  sym =>
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    · tactic => exact Or.inr rfl
    · tactic =>
        intro _ j hj
        have h0 : (rd32Bv64 certBs 16).toNat = 0 := by
          have h1 : rd32Bv64 certBs 16 = 0#64 := by assumption
          rw [h1]; rfl
        rw [rd32Bv64_toNat] at h0
        change j < (rd32Bs certBs 16).toNat at hj
        omega
    · fcall hRd32
      fsteps_nogrp
      fcall hRd32
      fsteps_nogrp
      fcall hCertSec
      fsteps_nogrp
      fcall hCertSec
      fsteps_nogrp
      ftactic =>
        have hnx_off0 : (BitVec.ofNat 64
            (certSecOff (certHdrFromBs certBs).layout (2 : BitVec 64).toNat)).toNat =
            ch.layout.nodeXOff := by
          change (BitVec.ofNat 64 ch.layout.nodeXOff).toNat = ch.layout.nodeXOff
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hpx_off0 : (BitVec.ofNat 64
            (certSecOff (certHdrFromBs certBs).layout (3 : BitVec 64).toNat)).toNat =
            ch.layout.poolXOff := by
          change (BitVec.ofNat 64 ch.layout.poolXOff).toNat = ch.layout.poolXOff
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hnx_eq0 : (rd32Bv64 certBs (16 : BitVec 64).toNat).toNat = ch.nNodesX.toNat :=
          rd32Bv64_toNat certBs 16
        have hpx_eq0 : (rd32Bv64 certBs (20 : BitVec 64).toNat).toNat = ch.nPoolX.toNat :=
          rd32Bv64_toNat certBs 20
        have hlx_eq0 : (rd32Bv64 certBs (24 : BitVec 64).toNat).toNat = ch.nLitX.toNat :=
          rd32Bv64_toNat certBs 24
        generalize hnx_bv :
          BitVec.ofNat 64 (certSecOff (certHdrFromBs certBs).layout (2 : BitVec 64).toNat) = nxOff
        generalize hpx_bv :
          BitVec.ofNat 64 (certSecOff (certHdrFromBs certBs).layout (3 : BitVec 64).toNat) = pxOff
        generalize hnx_v : rd32Bv64 certBs (16 : BitVec 64).toNat = nNx
        generalize hpx_v : rd32Bv64 certBs (20 : BitVec 64).toNat = nPx
        generalize hlx_v : rd32Bv64 certBs (24 : BitVec 64).toNat = nLx
        rw [hnx_bv] at hnx_off0; rw [hpx_bv] at hpx_off0
        rw [hnx_v] at hnx_eq0; rw [hpx_v] at hpx_eq0; rw [hlx_v] at hlx_eq0
        clear hnx_bv hpx_bv hnx_v hpx_v hlx_v hc64
        refine wp_loop_inv (ts := [i64])
          (fun (j, ()) ml =>
            ml = mem ∧ j.toNat ≤ ch.nNodesX.toNat ∧
            CertNodesWireValid certBs ch.layout.nodeXOff ch.layout.poolXOff
              nPNodes.toNat j.toNat ch.nPoolX.toNat ch.nLitX.toNat totSorts.toNat)
          (fun (j, ()) _ => ch.nNodesX.toNat - j.toNat)
          (fun J hJ => ?_) (fun J (j, ()) ml hi ih => ?_)
        · sym =>
            fsteps
            tactic => exact ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
        · rcases hi with ⟨rfl, hjle, hprev⟩
          sym =>
            fsteps_nogrp
            · fcall hRd32
              fsteps_nogrp
              fcall hRd32
              fsteps_nogrp
              fcall hRd32
              fsteps_nogrp
              fcall hRd32
              fsteps_nogrp
              · tactic => exact Or.inl rfl
              · tactic => exact fun h => absurd h (by decide)
              · fcall hOp
                fsteps_nogrp
                · tactic => exact Or.inl rfl
                · tactic => exact fun h => absurd h (by decide)
                · tactic => exact Or.inl rfl
                · tactic => exact fun h => absurd h (by decide)
                · ftactic =>
                    have hjLt : j.toNat < ch.nNodesX.toNat := by bv_omega
                    have hr0 : (nxOff + j * 16).toNat = ch.layout.nodeXOff + 16 * j.toNat :=
                      by bv_omega
                    have hr4 : (nxOff + j * 16 + 4).toNat =
                        ch.layout.nodeXOff + 16 * j.toNat + 4 := by bv_omega
                    have hr8 : (nxOff + j * 16 + 8).toNat =
                        ch.layout.nodeXOff + 16 * j.toNat + 8 := by bv_omega
                    have hm8 : (nxOff.toNat + j.toNat * (16 : BitVec 64).toNat +
                        (8 : BitVec 64).toNat) % 2 ^ 64 =
                        ch.layout.nodeXOff + 16 * j.toNat + 8 := by bv_omega
                    have hm12 : (nxOff.toNat + j.toNat * (16 : BitVec 64).toNat +
                        (12 : BitVec 64).toNat) % 2 ^ 64 =
                        ch.layout.nodeXOff + 16 * j.toNat + 12 := by bv_omega
                    let roff := ch.layout.nodeXOff + 16 * j.toNat
                    let a0 := (rd32Bs certBs roff).toNat
                    let a1 := (rd32Bs certBs (roff + 4)).toNat
                    let w2 := rd32Bs certBs (roff + 8)
                    let op := w2.toUInt16.toNat
                    let ar := (w2 >>> 16).toUInt16.toNat
                    let sid := (rd32Bs certBs (roff + 12)).toNat
                    have ha0_eq : (rd32Bv64 certBs (nxOff + j * 16).toNat).toNat = a0 := by
                      rw [hr0, rd32Bv64_toNat]
                    have ha1_eq : (rd32Bv64 certBs (nxOff + j * 16 + 4).toNat).toNat = a1 := by
                      rw [hr4, rd32Bv64_toNat]
                    have har_eq : (rd32Bv64 certBs (nxOff + j * 16 + 8).toNat >>>
                        (16 : BitVec 64)).toNat = ar := by
                      rw [rd32Bv64_shr16_toNat', hr8]
                    have harLe : ar ≤ 6 := by
                      have h1 : ¬ (6 : BitVec 64).toNat <
                          (rd32Bv64 certBs ((nxOff.toNat + j.toNat * (16 : BitVec 64).toNat +
                            (8 : BitVec 64).toNat) % 2 ^ 64) >>> (16 : BitVec 64)).toNat :=
                        by assumption
                      rw [rd32Bv64_shr16_toNat', hm8] at h1
                      have h6 : (6 : BitVec 64).toNat = 6 := rfl; rw [h6] at h1
                      dsimp only [ar, w2, roff]; omega
                    have hopOk : scValidNodeOp op = true := by
                      have h1 : ¬ (if scValidNodeOp (rd32Bv64 certBs ((nxOff.toNat +
                          j.toNat * (16 : BitVec 64).toNat + (8 : BitVec 64).toNat) % 2 ^ 64) &&&
                          65535#64).toNat then 1#64 else 0#64) = 0#64 := by assumption
                      rw [rd32Bv64_and_65535_toNat', hm8] at h1
                      cases hc : scValidNodeOp op
                      · rw [hc] at h1; exact absurd rfl h1
                      · rfl
                    have hsidLt : sid < totSorts.toNat := by
                      have h1 : ¬ totSorts.toNat ≤
                          (rd32Bv64 certBs ((nxOff.toNat + j.toNat * (16 : BitVec 64).toNat +
                            (12 : BitVec 64).toNat) % 2 ^ 64)).toNat := by assumption
                      rw [hm12, rd32Bv64_toNat] at h1
                      dsimp only [sid, roff]; omega
                    have hret0 : Q (0#64, ()) ml :=
                      hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
                    generalize ha0_bv : rd32Bv64 certBs (nxOff + j * 16).toNat = a0Bv
                    generalize ha1_bv : rd32Bv64 certBs (nxOff + j * 16 + 4).toNat = a1Bv
                    generalize hw2_bv : rd32Bv64 certBs (nxOff + j * 16 + 8).toNat = w2Bv
                    rw [ha0_bv] at ha0_eq; rw [ha1_bv] at ha1_eq
                    rw [hw2_bv] at har_eq
                    clear ha0_bv ha1_bv hw2_bv hr0 hr4 hr8 hm8 hm12
                    refine wp_join_group
                      (fun _ m1 => m1 = ml ∧
                        (ar = 1 → a0 < nPNodes.toNat + j.toNat) ∧
                        (ar = 2 → a0 < nPNodes.toNat + j.toNat ∧ a1 < nPNodes.toNat + j.toNat) ∧
                        (ar = 3 → a0 + a1 ≤ ch.nPoolX.toNat ∧
                          ∀ k < a1, (rd32Bs certBs (ch.layout.poolXOff + 4 * (a0 + k))).toNat <
                            nPNodes.toNat + j.toNat) ∧
                        (ar = 4 → a0 + a1 ≤ ch.nLitX.toNat) ∧
                        (ar = 6 → a0 + a1 ≤ ch.nPoolX.toNat ∧
                          ∀ k, 1 ≤ k → k < a1 →
                            (rd32Bs certBs (ch.layout.poolXOff + 4 * (a0 + k))).toNat <
                              nPNodes.toNat + j.toNat))
                      (fun _ _ m1 ⟨hm1, h1, h2, h3, h4, h6⟩ => ?_) (fun J1 hJ1 => ?_)
                    · subst m1
                      sym =>
                        fsteps
                        · tactic => bv_omega
                        · tactic =>
                            have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                            refine ⟨rfl, by omega, fun k hk => ?_⟩
                            rw [hj1] at hk
                            by_cases hkj : k < j.toNat
                            · exact hprev k hkj
                            · have hkeq : k = j.toNat := by omega
                              subst hkeq
                              exact ⟨harLe, hopOk, hsidLt, h1, h2, h3, h4, h6⟩
                    · sym =>
                        fsteps
                        · tactic => exact hret0
                        · tactic =>
                            have har1 : ar = 1 := by
                              have h1 : w2Bv >>> (16 : BitVec 64) = 1#64 := by assumption
                              rw [← har_eq, h1]; rfl
                            exact ⟨rfl, fun _ => by bv_omega, fun h => by omega,
                              fun h => by omega, fun h => by omega, fun h => by omega⟩
                        · tactic => exact hret0
                        · tactic => exact hret0
                        · tactic =>
                            have har2 : ar = 2 := by
                              have h1 : w2Bv >>> (16 : BitVec 64) = 2#64 := by assumption
                              rw [← har_eq, h1]; rfl
                            exact ⟨rfl, fun h => by omega, fun _ => ⟨by bv_omega, by bv_omega⟩,
                              fun h => by omega, fun h => by omega, fun h => by omega⟩
                        · tactic => exact hret0
                        · tactic => exact hret0
                        · fcall hIds
                          rename_i rcIds hrc01 hrcOk
                          fsteps
                          · tactic => exact hret0
                          · tactic =>
                              have har3 : ar = 3 := by
                                have h1 : w2Bv >>> (16 : BitVec 64) = 3#64 := by assumption
                                rw [← har_eq, h1]; rfl
                              have hsumLe : a0 + a1 ≤ ch.nPoolX.toNat := by bv_omega
                              have hrc1 : rcIds = 1#64 := by
                                rcases hrc01 with rfl | rfl
                                · exfalso; exact absurd rfl (by assumption)
                                · rfl
                              have hall := hrcOk hrc1
                              have hpoff : (pxOff + a0Bv * 4).toNat =
                                  ch.layout.poolXOff + 4 * a0 := by bv_omega
                              have hgid : (nPNodes + j).toNat = nPNodes.toNat + j.toNat :=
                                by bv_omega
                              refine ⟨rfl, fun h => by omega, fun h => by omega,
                                fun _ => ⟨hsumLe, fun k hk => ?_⟩,
                                fun h => by omega, fun h => by omega⟩
                              have hlt := hall k (by omega)
                              rw [hpoff, hgid] at hlt
                              rwa [show ch.layout.poolXOff + 4 * a0 + 4 * k =
                                ch.layout.poolXOff + 4 * (a0 + k) by omega] at hlt
                        · tactic => exact hret0
                        · tactic => exact hret0
                        · tactic =>
                            have har4 : ar = 4 := by
                              have h1 : w2Bv >>> (16 : BitVec 64) = 4#64 := by assumption
                              rw [← har_eq, h1]; rfl
                            exact ⟨rfl, fun h => by omega, fun h => by omega,
                              fun h => by omega, fun _ => by bv_omega, fun h => by omega⟩
                        · tactic => exact hret0
                        · tactic => exact hret0
                        · fcall hIds
                          rename_i rcIds hrc01 hrcOk
                          fsteps
                          · tactic => exact hret0
                          · tactic =>
                              have har6 : ar = 6 := by
                                have h1 : w2Bv >>> (16 : BitVec 64) = 6#64 := by assumption
                                rw [← har_eq, h1]; rfl
                              have hsumLe : a0 + a1 ≤ ch.nPoolX.toNat := by bv_omega
                              have hrc1 : rcIds = 1#64 := by
                                rcases hrc01 with rfl | rfl
                                · exfalso; exact absurd rfl (by assumption)
                                · rfl
                              have hall := hrcOk hrc1
                              have hpoff : (pxOff + (a0Bv + 1) * 4).toNat =
                                  ch.layout.poolXOff + 4 * (a0 + 1) := by bv_omega
                              have hgid : (nPNodes + j).toNat = nPNodes.toNat + j.toNat :=
                                by bv_omega
                              refine ⟨rfl, fun h => by omega, fun h => by omega,
                                fun h => by omega, fun h => by omega,
                                fun _ => ⟨hsumLe, fun k hk1 hk => ?_⟩⟩
                              have hlt := hall (k - 1) (by bv_omega)
                              rw [hpoff, hgid] at hlt
                              rwa [show ch.layout.poolXOff + 4 * (a0 + 1) + 4 * (k - 1) =
                                ch.layout.poolXOff + 4 * (a0 + k) by omega] at hlt
                        · tactic =>
                            have har6 : ar = 6 := by
                              have h1 : w2Bv >>> (16 : BitVec 64) = 6#64 := by assumption
                              rw [← har_eq, h1]; rfl
                            have hsumLe : a0 + a1 ≤ ch.nPoolX.toNat := by bv_omega
                            have ha10 : a1 = 0 := by bv_omega
                            exact ⟨rfl, fun h => by omega, fun h => by omega,
                              fun h => by omega, fun h => by omega,
                              fun _ => ⟨hsumLe, fun k hk1 hk => by omega⟩⟩
                        · tactic =>
                            have hne : ∀ v : Nat, v < 2 ^ 64 →
                                ¬ w2Bv >>> (16 : BitVec 64) = BitVec.ofNat 64 v →
                                ar ≠ v := by
                              intro v hv h1 heq; apply h1
                              apply BitVec.eq_of_toNat_eq
                              rw [har_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]; exact heq
                            have h1 := hne 1 (by decide) (by assumption)
                            have h2 := hne 2 (by decide) (by assumption)
                            have h3 := hne 3 (by decide) (by assumption)
                            have h4 := hne 4 (by decide) (by assumption)
                            have h6 := hne 6 (by decide) (by assumption)
                            exact ⟨rfl, fun h => absurd h h1, fun h => absurd h h2,
                              fun h => absurd h h3, fun h => absurd h h4, fun h => absurd h h6⟩
            · tactic => exact Or.inr rfl
            · tactic =>
                have hjeq : j.toNat = ch.nNodesX.toNat := by bv_omega
                rw [hjeq] at hprev; exact fun _ => hprev

/-- `sc_validate_steps` satisfies `scValidateStepsSpec`. -/
theorem sc_validate_steps_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hOp : Γ.Has "sc_is_valid_step_op" scIsValidStepOpSpec)
    (hIds : Γ.Has "sc_validate_ids_lt" scValidateIdsLtSpec) :
    ∀ xs m Q X, scValidateStepsSpec xs m Q X → Func.wp Γ sc_validate_steps_body xs m Q X := by
  rintro ⟨certPtr, stepOff, stepWords, nSteps, totNodes, ⟨⟩⟩ mem Q X
    ⟨bs, stepWs, R, hm, hfit, hswMax, hnsMax, htnMax, hlen60, hdec, hQ⟩
  obtain ⟨_, hsz, hget⟩ := decodeU32Array?_elim hdec
  have hgetD : ∀ k < stepWords.toNat, stepWs.getD k 0 = rd32Bs bs (stepOff.toNat + 4 * k) := by
    intro k hk
    have h1 := hget k hk
    have hk' : k < stepWs.size := by omega
    rw [Array.getElem?_eq_getElem hk', Option.some.injEq] at h1
    simpa [Array.getD, hk'] using h1
  unfold Func.wp sc_validate_steps_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64, i64])
        (fun (pos, s, ()) ml =>
          ml = mem ∧ s.toNat ≤ nSteps.toNat ∧ pos.toNat ≤ stepWords.toNat ∧
          (StepsValidFrom stepWs totNodes.toNat (nSteps.toNat - s.toNat) pos.toNat s.toNat →
            StepsValidFrom stepWs totNodes.toNat nSteps.toNat 0 0))
        (fun (_, s, ()) _ => nSteps.toNat - s.toNat)
        (fun J hJ => ?_) (fun J (pos, s, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, fun h => by simpa using h⟩
      · rcases hi with ⟨rfl, hsle, hple, hcont⟩
        sym =>
          fsteps_nogrp
          · tactic => exact Or.inl rfl
          · tactic => exact fun h => absurd h (by decide)
          · fcall hRd32
            fsteps_nogrp
            fcall hRd32
            fsteps_nogrp
            fcall hRd32
            fsteps_nogrp
            fcall hRd32
            fsteps_nogrp
            fcall hOp
            fsteps_nogrp
            · tactic => exact Or.inl rfl
            · tactic => exact fun h => absurd h (by decide)
            · ftactic =>
                have hsLt : s.toNat < nSteps.toNat := by bv_omega
                have hp4 : pos.toNat + 4 ≤ stepWords.toNat := by bv_omega
                have ho2 : (stepOff + (pos + 2) * 4).toNat =
                    stepOff.toNat + 4 * (pos.toNat + 2) := by bv_omega
                have ho3 : (stepOff + (pos + 3) * 4).toNat =
                    stepOff.toNat + 4 * (pos.toNat + 3) := by bv_omega
                have hm0 : (stepOff.toNat + pos.toNat * (4 : BitVec 64).toNat) % 2 ^ 64 =
                    stepOff.toNat + 4 * pos.toNat := by bv_omega
                have hm1 : (stepOff.toNat + (pos.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 *
                    (4 : BitVec 64).toNat) % 2 ^ 64 =
                    stepOff.toNat + 4 * (pos.toNat + 1) := by bv_omega
                have hm2 : (stepOff.toNat + (pos.toNat + (2 : BitVec 64).toNat) % 2 ^ 64 *
                    (4 : BitVec 64).toNat) % 2 ^ 64 =
                    stepOff.toNat + 4 * (pos.toNat + 2) := by bv_omega
                have hm3 : (stepOff.toNat + (pos.toNat + (3 : BitVec 64).toNat) % 2 ^ 64 *
                    (4 : BitVec 64).toNat) % 2 ^ 64 =
                    stepOff.toNat + 4 * (pos.toNat + 3) := by bv_omega
                have hw0 : stepWs.getD pos.toNat 0 = rd32Bs bs (stepOff.toNat + 4 * pos.toNat) := by
                  unfold Array.getD; exact hgetD pos.toNat (by omega)
                have hw1 : stepWs.getD (pos.toNat + 1) 0 =
                    rd32Bs bs (stepOff.toNat + 4 * (pos.toNat + 1)) := by
                  unfold Array.getD; exact hgetD (pos.toNat + 1) (by omega)
                have hw2 : stepWs.getD (pos.toNat + 2) 0 =
                    rd32Bs bs (stepOff.toNat + 4 * (pos.toNat + 2)) := by
                  unfold Array.getD; exact hgetD (pos.toNat + 2) (by omega)
                have hw3 : stepWs.getD (pos.toNat + 3) 0 =
                    rd32Bs bs (stepOff.toNat + 4 * (pos.toNat + 3)) := by
                  unfold Array.getD; exact hgetD (pos.toNat + 3) (by omega)
                have hopOk :
                    (StepOp.ofUInt16? (stepWs.getD pos.toNat 0).toUInt16).isSome = true := by
                  have h1 : ¬ (if scValidStepOp (rd32Bv64 bs ((stepOff.toNat +
                      pos.toNat * (4 : BitVec 64).toNat) % 2 ^ 64) &&& 65535#64).toNat then
                      1#64 else 0#64) = 0#64 := by assumption
                  rw [rd32Bv64_and_65535_toNat', hm0, ← hw0] at h1
                  have h2 : scValidStepOp (stepWs.getD pos.toNat 0).toUInt16.toNat = true := by
                    cases hc : scValidStepOp (stepWs.getD pos.toNat 0).toUInt16.toNat
                    · rw [hc] at h1; exact absurd rfl h1
                    · rfl
                  exact scValidStepOp_imp_isSome h2
                refine wp_join_group
                  (fun _ m1 => m1 = ml ∧
                    (stepWs.getD (pos.toNat + 1) 0 = noneId ∨
                     (stepWs.getD (pos.toNat + 1) 0).toNat < totNodes.toNat))
                  (fun _ _ m1 ⟨hm1', hconcl⟩ => ?_) (fun J1 hJ1 => ?_)
                · subst m1
                  sym =>
                    fsteps_nogrp
                    · tactic => exact Or.inl rfl
                    · tactic => exact fun h => absurd h (by decide)
                    · tactic => exact Or.inl rfl
                    · tactic => exact fun h => absurd h (by decide)
                    · tactic => exact Or.inl rfl
                    · tactic => exact fun h => absurd h (by decide)
                    · fcall hIds
                      rename_i rcIds hrc01 hrcOk
                      fsteps
                      · tactic => exact Or.inl rfl
                      · tactic => exact fun h => absurd h (by decide)
                      · tactic => bv_omega
                      · tactic =>
                          have hnpVal : (rd32Bv64 bs (stepOff + (pos + 2) * 4).toNat).toNat =
                              (stepWs.getD (pos.toNat + 2) 0).toNat := by
                            rw [ho2, rd32Bv64_toNat]; unfold Array.getD
                            rw [hgetD (pos.toNat + 2) (by omega)]
                          have hnaVal : (rd32Bv64 bs (stepOff + (pos + 3) * 4).toNat).toNat =
                              (stepWs.getD (pos.toNat + 3) 0).toNat := by
                            rw [ho3, rd32Bv64_toNat]; unfold Array.getD
                            rw [hgetD (pos.toNat + 3) (by omega)]
                          have hnpLe : (stepWs.getD (pos.toNat + 2) 0).toNat ≤
                              stepWords.toNat := by
                            have h1 : ¬ stepWords.toNat <
                                (rd32Bv64 bs ((stepOff.toNat +
                                  (pos.toNat + (2 : BitVec 64).toNat) % 2 ^ 64 *
                                    (4 : BitVec 64).toNat) % 2 ^ 64)).toNat := by assumption
                            rw [hm2, rd32Bv64_toNat] at h1
                            have : (stepWs.getD (pos.toNat + 2) 0).toNat =
                                (rd32Bs bs (stepOff.toNat + 4 * (pos.toNat + 2))).toNat := by
                              unfold Array.getD; rw [hgetD (pos.toNat + 2) (by omega)]
                            omega
                          have hnaLe : (stepWs.getD (pos.toNat + 3) 0).toNat ≤
                              stepWords.toNat := by
                            have h1 : ¬ stepWords.toNat <
                                (rd32Bv64 bs ((stepOff.toNat +
                                  (pos.toNat + (3 : BitVec 64).toNat) % 2 ^ 64 *
                                    (4 : BitVec 64).toNat) % 2 ^ 64)).toNat := by assumption
                            rw [hm3, rd32Bv64_toNat] at h1
                            have : (stepWs.getD (pos.toNat + 3) 0).toNat =
                                (rd32Bs bs (stepOff.toNat + 4 * (pos.toNat + 3))).toNat := by
                              unfold Array.getD; rw [hgetD (pos.toNat + 3) (by omega)]
                            omega
                          have hsumLe : pos.toNat + 4 + (stepWs.getD (pos.toNat + 2) 0).toNat +
                              (stepWs.getD (pos.toNat + 3) 0).toNat ≤ stepWords.toNat := by
                            have h1 : ¬ stepWords.toNat <
                                (pos.toNat + (4 : BitVec 64).toNat +
                                  (rd32Bv64 bs ((stepOff.toNat +
                                    (pos.toNat + (2 : BitVec 64).toNat) % 2 ^ 64 *
                                      (4 : BitVec 64).toNat) % 2 ^ 64)).toNat +
                                  (rd32Bv64 bs ((stepOff.toNat +
                                    (pos.toNat + (3 : BitVec 64).toNat) % 2 ^ 64 *
                                      (4 : BitVec 64).toNat) % 2 ^ 64)).toNat) % 2 ^ 64 :=
                              by assumption
                            rw [hm2, hm3, rd32Bv64_toNat, rd32Bv64_toNat] at h1
                            have e2 : (stepWs.getD (pos.toNat + 2) 0).toNat =
                                (rd32Bs bs (stepOff.toNat + 4 * (pos.toNat + 2))).toNat := by
                              unfold Array.getD; rw [hgetD (pos.toNat + 2) (by omega)]
                            have e3 : (stepWs.getD (pos.toNat + 3) 0).toNat =
                                (rd32Bs bs (stepOff.toNat + 4 * (pos.toNat + 3))).toNat := by
                              unfold Array.getD; rw [hgetD (pos.toNat + 3) (by omega)]
                            have h4 : (4 : BitVec 64).toNat = 4 := rfl; rw [h4] at h1
                            have hlt64 : pos.toNat + 4 + (stepWs.getD (pos.toNat + 2) 0).toNat +
                                (stepWs.getD (pos.toNat + 3) 0).toNat < 2 ^ 64 := by omega
                            rw [← e2, ← e3, Nat.mod_eq_of_lt hlt64] at h1; omega
                          have hrc1 : rcIds = 1#64 := by
                            rcases hrc01 with rfl | rfl
                            · exfalso; exact absurd rfl (by assumption)
                            · rfl
                          have hprem := hrcOk hrc1
                          have hpoff : (stepOff + (pos + 4) * 4).toNat =
                              stepOff.toNat + 4 * (pos.toNat + 4) := by bv_omega
                          have hs1 : (s + 1).toNat = s.toNat + 1 := by bv_omega
                          have hpNext : (pos + 4 + rd32Bv64 bs (stepOff + (pos + 2) * 4).toNat +
                              rd32Bv64 bs (stepOff + (pos + 3) * 4).toNat).toNat =
                              pos.toNat + 4 + (stepWs.getD (pos.toNat + 2) 0).toNat +
                              (stepWs.getD (pos.toNat + 3) 0).toNat := by
                            rw [← hnpVal, ← hnaVal]; bv_omega
                          refine ⟨rfl, by omega, by omega, fun hrest => ?_⟩
                          rw [hs1, hpNext] at hrest
                          apply hcont
                          have hsub : nSteps.toNat - s.toNat =
                              (nSteps.toNat - (s.toNat + 1)) + 1 := by omega
                          rw [hsub]
                          refine ⟨by omega, hopOk, hconcl, by omega, fun p hp => ?_, hrest⟩
                          have hp' : p < (rd32Bv64 bs (stepOff + (pos + 2) * 4).toNat).toNat := by
                            rw [hnpVal]; exact hp
                          have hlt := hprem p hp'
                          rw [hpoff] at hlt
                          have hg : stepWs.getD (pos.toNat + 4 + p) 0 =
                              rd32Bs bs (stepOff.toNat + 4 * (pos.toNat + 4 + p)) := by
                            unfold Array.getD; exact hgetD (pos.toNat + 4 + p) (by omega)
                          rw [hg]
                          rwa [show stepOff.toNat + 4 * (pos.toNat + 4) + 4 * p =
                            stepOff.toNat + 4 * (pos.toNat + 4 + p) by omega] at hlt
                · sym =>
                    fsteps
                    · tactic => exact Or.inl rfl
                    · tactic => exact fun h => absurd h (by decide)
                    · tactic =>
                        refine ⟨rfl, Or.inr ?_⟩
                        have h1 : ¬ totNodes.toNat ≤ (rd32Bv64 bs ((stepOff.toNat +
                            (pos.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 *
                              (4 : BitVec 64).toNat) % 2 ^ 64)).toNat := by assumption
                        rw [hm1, rd32Bv64_toNat, ← hw1] at h1; omega
                    · tactic =>
                        refine ⟨rfl, Or.inl ?_⟩
                        have h1 : rd32Bv64 bs ((stepOff.toNat +
                            (pos.toNat + (1 : BitVec 64).toNat) % 2 ^ 64 *
                              (4 : BitVec 64).toNat) % 2 ^ 64) = 0xFFFFFFFF#64 := by assumption
                        rw [hm1] at h1
                        rw [hw1]
                        exact rd32Bs_eq_noneId_of_bv' bs (stepOff.toNat + 4 * (pos.toNat + 1)) h1
          · tactic => exact Or.inl rfl
          · tactic => exact fun h => absurd h (by decide)
          · tactic => exact Or.inr rfl
          · tactic =>
              intro _
              have hseq : s.toNat = nSteps.toNat := by bv_omega
              have hpeq : pos.toNat = stepWords.toNat := by bv_omega
              apply hcont
              rw [hseq, Nat.sub_self, hpeq]
              simp [StepsValidFrom, hsz]

/-! ## Additional Validators (`sc_validate_prob_ext_closed`, `sc_check_*`) -/

private theorem decodeLimbsNat_pos_of_elem_ne {lits : Array UInt64} {off cnt k : Nat} {w : UInt64}
    (hk : k < cnt) (hw : lits[off + k]? = some w) (hne : w ≠ 0) :
    0 < decodeLimbsNat lits off cnt := by
  induction cnt generalizing off k with
  | zero => omega
  | succ cnt ih =>
    unfold decodeLimbsNat
    cases k with
    | zero =>
      simp only [Nat.add_zero] at hw
      have hgd : lits.getD off 0 = w := by simp [Array.getD_eq_getD_getElem?, hw]
      rw [hgd]
      have hwPos : 0 < w.toNat := by
        cases Nat.eq_zero_or_pos w.toNat with
        | inl h0 =>
          exfalso; apply hne
          exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
        | inr hp => exact hp
      exact Nat.lt_of_lt_of_le hwPos (Nat.le_add_right _ _)
    | succ k' =>
      have hrec := ih (off := off + 1) (k := k') (by omega)
        (by rwa [show off + 1 + k' = off + (k' + 1) by omega])
      have hmul : 0 < 2 ^ 64 * decodeLimbsNat lits (off + 1) cnt :=
        Nat.mul_pos (by decide) hrec
      exact Nat.lt_of_lt_of_le hmul (Nat.le_add_left _ _)

/-- `sc_validate_prob_ext_closed` satisfies `scValidateProbExtClosedSpec`. -/
theorem sc_validate_prob_ext_closed_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hIds : Γ.Has "sc_validate_ids_lt" scValidateIdsLtSpec) :
    ∀ xs m Q X, scValidateProbExtClosedSpec xs m Q X →
      Func.wp Γ sc_validate_prob_ext_closed_body xs m Q X := by
  rintro ⟨probPtr, ⟨⟩⟩ mem Q X ⟨prob, probBytes, R, hm, hprob, hQ⟩
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 : probBytes.length < 2 ^ 60 := hv.len_lt
  have hlen64 : 64 ≤ probBytes.length := hv.len_64
  have hns : (rd32Bs probBytes 8).toNat = prob.sorts.size := hv.nSorts_eq
  have hny : (rd32Bs probBytes 12).toNat = prob.syms.size := hv.nSyms_eq
  have hnn : (rd32Bs probBytes 16).toNat = prob.nodes.size := hv.nNodes_eq
  have hnp : (rd32Bs probBytes 20).toNat = prob.pool.size := hv.nPool_eq
  have hnl : (rd32Bs probBytes 24).toNat = prob.lits.size := hv.nLit_eq
  have hsb := hv.sym_bound
  have hnb := hv.node_bound
  have hpb := hv.pool_bound
  unfold Func.wp sc_validate_prob_ext_closed_body
  sym =>
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hProbSec
    fsteps_nogrp
    fcall hProbSec
    fsteps_nogrp
    fcall hProbSec
    fsteps_nogrp
    ftactic =>
      have hsymOff0 : (BitVec.ofNat 64
          (probSecOff (probHdrFromBs probBytes).layout (1 : BitVec 64).toNat)).toNat =
          prob.hdr.layout.symOff := by
        rw [hv.hdr_eq]; change (BitVec.ofNat 64 prob.hdr.layout.symOff).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hnodeOff0 : (BitVec.ofNat 64
          (probSecOff (probHdrFromBs probBytes).layout (2 : BitVec 64).toNat)).toNat =
          prob.hdr.layout.nodeOff := by
        rw [hv.hdr_eq]; change (BitVec.ofNat 64 prob.hdr.layout.nodeOff).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hpoolOff0 : (BitVec.ofNat 64
          (probSecOff (probHdrFromBs probBytes).layout (3 : BitVec 64).toNat)).toNat =
          prob.hdr.layout.poolOff := by
        rw [hv.hdr_eq]; change (BitVec.ofNat 64 prob.hdr.layout.poolOff).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hnsBv : (rd32Bv64 probBytes (8 : BitVec 64).toNat).toNat = prob.sorts.size := by
        rw [rd32Bv64_toNat]; exact hns
      have hnyBv : (rd32Bv64 probBytes (12 : BitVec 64).toNat).toNat = prob.syms.size := by
        rw [rd32Bv64_toNat]; exact hny
      have hnnBv : (rd32Bv64 probBytes (16 : BitVec 64).toNat).toNat = prob.nodes.size := by
        rw [rd32Bv64_toNat]; exact hnn
      have hnpBv : (rd32Bv64 probBytes (20 : BitVec 64).toNat).toNat = prob.pool.size := by
        rw [rd32Bv64_toNat]; exact hnp
      have hnlBv : (rd32Bv64 probBytes (24 : BitVec 64).toNat).toNat = prob.lits.size := by
        rw [rd32Bv64_toNat]; exact hnl
      generalize gns : rd32Bv64 probBytes (8 : BitVec 64).toNat = nSortsBv
      generalize gny : rd32Bv64 probBytes (12 : BitVec 64).toNat = nSymsBv
      generalize gnn : rd32Bv64 probBytes (16 : BitVec 64).toNat = nNodesBv
      generalize gnp : rd32Bv64 probBytes (20 : BitVec 64).toNat = nPoolBv
      generalize gnl : rd32Bv64 probBytes (24 : BitVec 64).toNat = nLitBv
      generalize gso : BitVec.ofNat 64
        (probSecOff (probHdrFromBs probBytes).layout (1 : BitVec 64).toNat) = symOffBv
      generalize gno : BitVec.ofNat 64
        (probSecOff (probHdrFromBs probBytes).layout (2 : BitVec 64).toNat) = nodeOffBv
      generalize gpo : BitVec.ofNat 64
        (probSecOff (probHdrFromBs probBytes).layout (3 : BitVec 64).toNat) = poolOffBv
      rw [gns] at hnsBv; rw [gny] at hnyBv; rw [gnn] at hnnBv
      rw [gnp] at hnpBv; rw [gnl] at hnlBv
      rw [gso] at hsymOff0; rw [gno] at hnodeOff0; rw [gpo] at hpoolOff0
      clear gns gny gnn gnp gnl gso gno gpo
      refine wp_loop_inv (ts := [i64])
        (fun (i, ()) ml =>
          ml = mem ∧ i.toNat ≤ prob.syms.size ∧
          ∀ k < i.toNat, ∀ sr, prob.syms[k]? = some sr →
            sr.retSort.toNat < prob.sorts.size ∧
            sr.argPoolOff.toNat + sr.arity.toNat ≤ prob.pool.size ∧
            ∀ a < sr.arity.toNat, ∃ sid, prob.pool[sr.argPoolOff.toNat + a]? = some sid ∧
              sid.toNat < prob.sorts.size)
        (fun (i, ()) _ => prob.syms.size - i.toNat)
        (fun J hJ => ?_) (fun J (i, ()) ml hi ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
      · rcases hi with ⟨rfl, hile, hprevS⟩
        sym =>
          fsteps_nogrp
          · fcall hRd32
            fsteps_nogrp
            fcall hRd32
            fsteps_nogrp
            fcall hRd32
            ftactic =>
              have hiLt : i.toNat < prob.syms.size := by bv_omega
              obtain ⟨sym, hsym, _, hsar, hsret, hspoff⟩ := hv.sym_get i.toNat hiLt
              have hr4 : (symOffBv + i * 16 + 4).toNat =
                  prob.hdr.layout.symOff + 16 * i.toNat + 4 := by bv_omega
              have hr8 : (symOffBv + i * 16 + 8).toNat =
                  prob.hdr.layout.symOff + 16 * i.toNat + 8 := by bv_omega
              have hr12 : (symOffBv + i * 16 + 12).toNat =
                  prob.hdr.layout.symOff + 16 * i.toNat + 12 := by bv_omega
              generalize gsw1 : rd32Bv64 probBytes (symOffBv + i * 16 + 4).toNat = sw1Bv
              generalize gsret : rd32Bv64 probBytes (symOffBv + i * 16 + 8).toNat = sretBv
              generalize gspoff : rd32Bv64 probBytes (symOffBv + i * 16 + 12).toNat = spoffBv
              have harEq : (sw1Bv >>> (8 : Nat)).toNat = sym.arity.toNat := by
                rw [← gsw1]
                change (rd32Bv64 probBytes (symOffBv + i * 16 + 4).toNat >>>
                  (8 : BitVec 64)).toNat = _
                rw [rd32Bv64_shr8_toNat, hr4, hsar]
              have hretEq : sretBv.toNat = sym.retSort.toNat := by
                rw [← gsret, rd32Bv64_toNat, hr8, hsret]
              have hpoffEq : spoffBv.toNat = sym.argPoolOff.toNat := by
                rw [← gspoff, rd32Bv64_toNat, hr12, hspoff]
              clear gsw1 gsret gspoff hr4 hr8 hr12
              have hsw1Div : sw1Bv.toNat / (2 ^ (8 : Nat)) = sym.arity.toNat := by
                rw [← harEq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
              sym =>
                fsteps_nogrp
                · tactic => exact hret0
                · tactic => exact hret0
                · tactic => exact hret0
                · fcall hIds
                  rename_i rcIds hrc01 hrcOk
                  fsteps
                  · tactic => exact hret0
                  · tactic => bv_omega
                  · tactic =>
                      have hi1 : (i + 1).toNat = i.toNat + 1 := by bv_omega
                      have hrc1 : rcIds = 1#64 := by
                        rcases hrc01 with rfl | rfl
                        · exact absurd rfl (by assumption)
                        · rfl
                      have hall := hrcOk hrc1
                      have hretLt : sym.retSort.toNat < prob.sorts.size := by bv_omega
                      have hsubLe : (sw1Bv >>> (8 : Nat)).toNat ≤ (nPoolBv - spoffBv).toNat := by
                        have h1 : ¬ (nPoolBv - spoffBv).toNat < (sw1Bv >>> (8 : Nat)).toNat := by
                          have h2 : ¬ (2 ^ 64 - spoffBv.toNat + nPoolBv.toNat) % 2 ^ 64 <
                              (sw1Bv >>> (8 : Nat)).toNat := by assumption
                          have h3 : (nPoolBv - spoffBv).toNat =
                              (2 ^ 64 - spoffBv.toNat + nPoolBv.toNat) % 2 ^ 64 := by bv_omega
                          omega
                        omega
                      rw [harEq] at hsubLe
                      have hplLe : sym.argPoolOff.toNat + sym.arity.toNat ≤ prob.pool.size := by
                        bv_omega
                      have hpoff : (poolOffBv + spoffBv * 4).toNat =
                          prob.hdr.layout.poolOff + 4 * sym.argPoolOff.toNat := by bv_omega
                      refine ⟨rfl, by omega, fun k hk sr hsr => ?_⟩
                      rw [hi1] at hk
                      by_cases hki : k < i.toNat
                      · exact hprevS k hki sr hsr
                      · have hkeq : k = i.toNat := by omega
                        subst hkeq
                        rw [hsym, Option.some.injEq] at hsr; subst hsr
                        refine ⟨hretLt, hplLe, fun a ha => ?_⟩
                        have hlt := hall a (by rw [harEq]; exact ha)
                        rw [hpoff, hnsBv] at hlt
                        rw [show prob.hdr.layout.poolOff + 4 * sym.argPoolOff.toNat + 4 * a =
                          prob.hdr.layout.poolOff + 4 * (sym.argPoolOff.toNat + a) by omega] at hlt
                        exact ⟨_, hv.pool_get (sym.argPoolOff.toNat + a) (by omega), hlt⟩
          · ftactic =>
              have hieq : i.toNat = prob.syms.size := by bv_omega
              rw [hieq] at hprevS
              refine wp_loop_inv (ts := [i64])
                (fun (j, ()) ml2 =>
                  ml2 = ml ∧ j.toNat ≤ prob.nodes.size ∧
                  ∀ k < j.toNat, ∀ nd, prob.nodes[k]? = some nd →
                    (nd.ar = .inline1 → nd.op = NodeOp.dtTester.toUInt16 →
                      nd.a1.toNat < prob.syms.size) ∧
                    (nd.ar = .symRef → nd.a0.toNat < prob.syms.size) ∧
                    (nd.ar = .literal → nd.a0.toNat + nd.a1.toNat ≤ prob.lits.size) ∧
                    (nd.ar = .pooled → nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size) ∧
                    (nd.ar = .symApp → nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size ∧
                      (1 ≤ nd.a1.toNat → ∃ sid, prob.pool[nd.a0.toNat]? = some sid ∧
                        sid.toNat < prob.syms.size)))
                (fun (j, ()) _ => prob.nodes.size - j.toNat)
                (fun J2 hJ2 => ?_) (fun J2 (j, ()) ml2 hj ih2 => ?_)
              · sym =>
                  fsteps
                  tactic => exact ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
              · rcases hj with ⟨rfl, hjle, hprevN⟩
                sym =>
                  fsteps_nogrp
                  · fcall hRd32
                    fsteps_nogrp
                    fcall hRd32
                    fsteps_nogrp
                    fcall hRd32
                    fsteps_nogrp
                    ftactic =>
                      have hjLt : j.toNat < prob.nodes.size := by bv_omega
                      obtain ⟨nd, hnd, ha0, ha1, hop, har, _⟩ := hv.node_get j.toNat hjLt
                      have hr0 : (nodeOffBv + j * 16).toNat =
                          prob.hdr.layout.nodeOff + 16 * j.toNat := by bv_omega
                      have hr4 : (nodeOffBv + j * 16 + 4).toNat =
                          prob.hdr.layout.nodeOff + 16 * j.toNat + 4 := by bv_omega
                      have hr8 : (nodeOffBv + j * 16 + 8).toNat =
                          prob.hdr.layout.nodeOff + 16 * j.toNat + 8 := by bv_omega
                      have ha0Eq : (rd32Bv64 probBytes (nodeOffBv + j * 16).toNat).toNat =
                          nd.a0.toNat := by rw [rd32Bv64_toNat, hr0, ha0]
                      have ha1Eq : (rd32Bv64 probBytes (nodeOffBv + j * 16 + 4).toNat).toNat =
                          nd.a1.toNat := by rw [rd32Bv64_toNat, hr4, ha1]
                      have hopEq : (rd32Bv64 probBytes (nodeOffBv + j * 16 + 8).toNat &&&
                          65535#64).toNat = nd.op.toNat := by
                        rw [rd32Bv64_and_65535_toNat, hr8, hop]
                      have harEq : (rd32Bv64 probBytes (nodeOffBv + j * 16 + 8).toNat >>>
                          (16 : BitVec 64)).toNat = nd.ar.toUInt16.toNat := by
                        rw [rd32Bv64_shr16_toNat, hr8, har]
                      generalize ga0 : rd32Bv64 probBytes (nodeOffBv + j * 16).toNat = a0Bv
                      generalize ga1 : rd32Bv64 probBytes (nodeOffBv + j * 16 + 4).toNat = a1Bv
                      generalize gw2 : rd32Bv64 probBytes (nodeOffBv + j * 16 + 8).toNat = w2Bv
                      rw [ga0] at ha0Eq; rw [ga1] at ha1Eq
                      rw [gw2] at hopEq harEq
                      clear ga0 ga1 gw2 hr0 hr4 hr8
                      refine wp_join_grp_mem
                        (fun _ =>
                          (nd.ar = .inline1 → nd.op = NodeOp.dtTester.toUInt16 →
                            nd.a1.toNat < prob.syms.size) ∧
                          (nd.ar = .symRef → nd.a0.toNat < prob.syms.size) ∧
                          (nd.ar = .literal → nd.a0.toNat + nd.a1.toNat ≤ prob.lits.size) ∧
                          (nd.ar = .pooled → nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size) ∧
                          (nd.ar = .symApp → nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size ∧
                            (1 ≤ nd.a1.toNat → ∃ sid, prob.pool[nd.a0.toNat]? = some sid ∧
                              sid.toNat < prob.syms.size)))
                        (fun _ hcur => ?_) (fun Jc hJc => ?_)
                      · sym =>
                          fsteps
                          · tactic => bv_omega
                          · tactic =>
                              have hj1 : (j + 1).toNat = j.toNat + 1 := by bv_omega
                              refine ⟨rfl, by omega, fun k hk n' hn' => ?_⟩
                              rw [hj1] at hk
                              by_cases hkj : k < j.toNat
                              · exact hprevN k hkj n' hn'
                              · have hkeq : k = j.toNat := by omega
                                subst hkeq
                                rw [hnd, Option.some.injEq] at hn'; subst hn'
                                exact hcur
                      · refine wp_join_grp_mem
                          (fun _ => ¬ (nd.ar = .inline1 ∧ nd.op = NodeOp.dtTester.toUInt16))
                          (fun _ hnotDt => ?_) (fun Je hJe => ?_)
                        · sym =>
                            fsteps
                            · tactic => exact hret0
                            · tactic =>
                                have har5 : nd.ar = .symRef :=
                                  arityCode_eq_symRef_of_shr16 harEq (by assumption)
                                exact ⟨fun h => absurd h (by rw [har5]; decide),
                                  fun _ => by bv_omega,
                                  fun h => absurd h (by rw [har5]; decide),
                                  fun h => absurd h (by rw [har5]; decide),
                                  fun h => absurd h (by rw [har5]; decide)⟩
                            · tactic => exact hret0
                            · tactic => exact hret0
                            · tactic =>
                                have har4 : nd.ar = .literal :=
                                  (arityCode_of_toNat (by
                                    have h1 : w2Bv >>> (16 : BitVec 64) = 4#64 := by assumption
                                    rw [← harEq, h1]; rfl)).2.2.2.2.1 rfl
                                exact ⟨fun h => absurd h (by rw [har4]; decide),
                                  fun h => absurd h (by rw [har4]; decide),
                                  fun _ => by bv_omega,
                                  fun h => absurd h (by rw [har4]; decide),
                                  fun h => absurd h (by rw [har4]; decide)⟩
                            · tactic => exact hret0
                            · tactic => exact hret0
                            · tactic =>
                                have har3 : nd.ar = .pooled :=
                                  arityCode_eq_pooled_of_shr16 harEq (by assumption)
                                exact ⟨fun h => absurd h (by rw [har3]; decide),
                                  fun h => absurd h (by rw [har3]; decide),
                                  fun h => absurd h (by rw [har3]; decide),
                                  fun _ => by bv_omega,
                                  fun h => absurd h (by rw [har3]; decide)⟩
                            · tactic => exact hret0
                            · tactic => exact hret0
                            · fcall hRd32
                              ftactic =>
                                have har6 : nd.ar = .symApp :=
                                  arityCode_eq_symApp_of_shr16 harEq (by assumption)
                                have hpl : nd.a0.toNat + nd.a1.toNat ≤ prob.pool.size := by bv_omega
                                have hpoff : (poolOffBv + a0Bv * 4).toNat =
                                    prob.hdr.layout.poolOff + 4 * nd.a0.toNat := by bv_omega
                                have hsidEq :
                                    (rd32Bv64 probBytes (poolOffBv + a0Bv * 4).toNat).toNat =
                                    (rd32Bs probBytes (prob.hdr.layout.poolOff +
                                      4 * nd.a0.toNat)).toNat := by rw [hpoff, rd32Bv64_toNat]
                                generalize gsid : rd32Bv64 probBytes (poolOffBv + a0Bv * 4).toNat =
                                  symIdBv
                                rw [gsid] at hsidEq; clear gsid
                                sym =>
                                  fsteps
                                  · tactic => exact hret0
                                  · tactic =>
                                      have hsidLt : (rd32Bs probBytes (prob.hdr.layout.poolOff +
                                          4 * nd.a0.toNat)).toNat < prob.syms.size := by bv_omega
                                      exact ⟨fun h => absurd h (by rw [har6]; decide),
                                        fun h => absurd h (by rw [har6]; decide),
                                        fun h => absurd h (by rw [har6]; decide),
                                        fun h => absurd h (by rw [har6]; decide),
                                        fun _ => ⟨hpl, fun hge1 =>
                                          ⟨_, hv.pool_get nd.a0.toNat (by omega), hsidLt⟩⟩⟩
                            · tactic =>
                                have har6 : nd.ar = .symApp :=
                                  arityCode_eq_symApp_of_shr16 harEq (by assumption)
                                exact ⟨fun h => absurd h (by rw [har6]; decide),
                                  fun h => absurd h (by rw [har6]; decide),
                                  fun h => absurd h (by rw [har6]; decide),
                                  fun h => absurd h (by rw [har6]; decide),
                                  fun _ => ⟨by bv_omega, fun hge1 => by bv_omega⟩⟩
                            · tactic =>
                                refine ⟨fun h1 hdt => (hnotDt ⟨h1, hdt⟩).elim,
                                  fun h5 => ?_, fun h4 => ?_, fun h3 => ?_, fun h6 => ?_⟩
                                · exfalso
                                  have hne : ¬ w2Bv >>> (16 : BitVec 64) = 5#64 := by assumption
                                  apply hne; apply BitVec.eq_of_toNat_eq; rw [harEq, h5]; rfl
                                · exfalso
                                  have hne : ¬ w2Bv >>> (16 : BitVec 64) = 4#64 := by assumption
                                  apply hne; apply BitVec.eq_of_toNat_eq; rw [harEq, h4]; rfl
                                · exfalso
                                  have hne : ¬ w2Bv >>> (16 : BitVec 64) = 3#64 := by assumption
                                  apply hne; apply BitVec.eq_of_toNat_eq; rw [harEq, h3]; rfl
                                · exfalso
                                  have hne : ¬ w2Bv >>> (16 : BitVec 64) = 6#64 := by assumption
                                  apply hne; apply BitVec.eq_of_toNat_eq; rw [harEq, h6]; rfl
                        · sym =>
                            fsteps
                            · tactic => exact hret0
                            · tactic =>
                                have har1 : nd.ar = .inline1 :=
                                  arityCode_eq_inline1_of_shr16 harEq (by assumption)
                                exact ⟨fun _ _ => by bv_omega,
                                  fun h => absurd h (by rw [har1]; decide),
                                  fun h => absurd h (by rw [har1]; decide),
                                  fun h => absurd h (by rw [har1]; decide),
                                  fun h => absurd h (by rw [har1]; decide)⟩
                            · tactic =>
                                rintro ⟨_, hdt⟩
                                have hne : ¬ w2Bv &&& 65535#64 = 163#64 := by assumption
                                apply hne; apply BitVec.eq_of_toNat_eq; rw [hopEq, hdt]; rfl
                            · tactic =>
                                rintro ⟨h1, _⟩
                                have hne : ¬ w2Bv >>> (16 : BitVec 64) = 1#64 := by assumption
                                apply hne; apply BitVec.eq_of_toNat_eq; rw [harEq, h1]; rfl
                  · tactic =>
                      refine hQ 1#64 (Or.inr rfl) fun _ => ?_
                      have hjeq : j.toNat = prob.nodes.size := by bv_omega
                      rw [hjeq] at hprevN
                      refine ⟨fun sr hsr => ?_, fun nd hnd => ?_⟩
                      · obtain ⟨k, hk, rfl⟩ :=
                          Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hsr)
                        exact hprevS k hk _ (Array.getElem?_eq_getElem hk)
                      · obtain ⟨k, hk, rfl⟩ :=
                          Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hnd)
                        exact hprevN k hk _ (Array.getElem?_eq_getElem hk)

private theorem nonZeroTopLimbB_and_pos_of_last_ne {xs : List UInt64} {top : UInt64}
    (hlast : xs.getLast? = some top) (hne : top ≠ 0) :
    nonZeroTopLimbB xs = true ∧ 0 < limbsToNat xs := by
  induction xs with
  | nil => cases hlast
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      have hpos : 0 < x.toNat := by
        cases Nat.eq_zero_or_pos x.toNat with
        | inl h0 =>
          exact absurd (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using h0))) hne
        | inr hp => exact hp
      exact ⟨by simp [nonZeroTopLimbB, hne], by simp [limbsToNat]; omega⟩
    | cons y ys =>
      have hlast' : (y :: ys).getLast? = some top := by simpa using hlast
      obtain ⟨hnz, hpos⟩ := ih hlast'
      refine ⟨by simpa [nonZeroTopLimbB] using hnz, ?_⟩
      unfold limbsToNat; omega

private theorem splitAtExact_append_left {α : Type} (xs ys : List α) :
    splitAtExact xs.length (xs ++ ys) = some (xs, ys) := by
  have hloop : ∀ (l1 l2 acc : List α),
      splitAtExactLoop l1.length (l1 ++ l2) acc = some (acc.reverse ++ l1, l2) := by
    intro l1; induction l1 with
    | nil => intro l2 acc; simp [splitAtExactLoop]
    | cons a t ih =>
      intro l2 acc
      simp only [List.length_cons, List.cons_append, splitAtExactLoop, ih, List.reverse_cons,
        List.append_assoc, List.nil_append]
  simpa [splitAtExact] using hloop xs ys []

private theorem limbsToRat?_multi_den1 {hdr top : UInt64} {pLimbs : List UInt64}
    (hlenPos : 1 ≤ pLimbs.length) (hlen32 : pLimbs.length < 2 ^ 32)
    (hhdr : hdr = UInt64.ofNat pLimbs.length <<< 1 ∨
      hdr = (UInt64.ofNat pLimbs.length <<< 1) ||| 1)
    (hlast : pLimbs.getLast? = some top) (htop : top ≠ 0) :
    (limbsToRat? (hdr :: (pLimbs ++ [1]))).isSome = true := by
  obtain ⟨hnz, hpos⟩ := nonZeroTopLimbB_and_pos_of_last_ne hlast htop
  have hpLenEq : (hdr >>> (1 : UInt64)).toNat = pLimbs.length := by
    have hmul : (UInt64.ofNat pLimbs.length <<< (1 : UInt64)).toNat = pLimbs.length * 2 := by
      rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat % 64 = 1 by decide,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : pLimbs.length < 2 ^ 64),
        Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
    rcases hhdr with rfl | rfl
    · rw [UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 by decide,
        hmul, Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
    · rw [UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 by decide,
        UInt64.toNat_or, hmul, show (1 : UInt64).toNat = 1 from rfl,
        Nat.shiftRight_eq_div_pow, Nat.pow_one]
      have hor : pLimbs.length * 2 ||| 1 = pLimbs.length * 2 + 1 := by
        apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_or]
        cases j with
        | zero => simp [Nat.testBit_zero]
        | succ k =>
          have h1 : (1 : Nat).testBit (k + 1) = false := by
            rw [Nat.testBit_lt_two_pow]; exact Nat.one_lt_two_pow (by omega)
          rw [h1, Bool.or_false]
          have h2 : pLimbs.length * 2 = 2 * pLimbs.length := by omega
          rw [h2]; simp [Nat.testBit_succ,
            show (2 * pLimbs.length + 1) / 2 = pLimbs.length by omega]
      rw [hor]; omega
  have hrecons : ((hdr &&& (1 : UInt64)) |||
      (UInt64.ofNat (hdr >>> (1 : UInt64)).toNat <<< (1 : UInt64))) = hdr := by
    apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [hpLenEq]
    rcases hhdr with rfl | rfl <;> (
      simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft,
        show (1 : UInt64).toBitVec = 1#64 from rfl,
        BitVec.getLsbD_or, BitVec.getLsbD_and]
      cases j with
      | zero => simp
      | succ k =>
        have h1 : (1#64 : BitVec 64).getLsbD (k + 1) = false := by
          rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_succ]
        simp [h1])
  have hbadF : (((hdr >>> (1 : UInt64)).toNat == 0) ||
      decide ((hdr >>> (1 : UInt64)).toNat ≥ 1 <<< 62) ||
      ((hdr &&& (1 : UInt64)) |||
        (UInt64.ofNat (hdr >>> (1 : UInt64)).toNat <<< (1 : UInt64)) != hdr)) = false := by
    rw [hrecons, bne_self_eq_false, hpLenEq]
    have h1 : (pLimbs.length == 0) = false := beq_false_of_ne (by omega)
    have h2 : decide (pLimbs.length ≥ 1 <<< 62) = false := by
      rw [decide_eq_false_iff_not]; change ¬ pLimbs.length ≥ 2 ^ 62; omega
    rw [h1, h2]; rfl
  have hposNe : (limbsToNat pLimbs == 0) = false := beq_false_of_ne (by omega)
  unfold limbsToRat?
  dsimp only
  rw [hbadF]
  simp only [Bool.false_eq_true, ↓reduceIte, hpLenEq, splitAtExact_append_left,
    List.isEmpty_cons, hnz, nonZeroTopLimbB, limbsToNat, hposNe,
    show (1 : UInt64).toNat + 0 * 2 ^ 64 = 1 by decide, Nat.gcd_one_right]
  simp

/-- `sc_check_lit_typed` satisfies `scCheckLitTypedSpec`. -/
theorem sc_check_lit_typed_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hRd64 : Γ.Has "sc_rd64" scRd64Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec) :
    ∀ xs m Q X, scCheckLitTypedSpec xs m Q X →
      Func.wp Γ sc_check_lit_typed_body xs m Q X := by
  rintro ⟨probPtr, a0, a1, op, rkind, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, sr, R, hm, hprob, ha032, ha132, hop16, hrkind, hQ⟩
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 : probBytes.length < 2 ^ 60 := hv.len_lt
  have hlen64 : 64 ≤ probBytes.length := hv.len_64
  have hnl : (rd32Bs probBytes 24).toNat = prob.lits.size := hv.nLit_eq
  have hlb := hv.lit_bound
  unfold Func.wp sc_check_lit_typed_body
  sym =>
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    · tactic => exact hret0
    · tactic => exact hret0
    · fcall hProbSec
      ftactic =>
        have hleLit : a0.toNat + a1.toNat ≤ prob.lits.size := by
          have hnlBv : (rd32Bv64 probBytes (24 : BitVec 64).toNat).toNat = prob.lits.size := by
            rw [rd32Bv64_toNat]; exact hnl
          bv_omega
        have hlitOff0 : (BitVec.ofNat 64
            (probSecOff (probHdrFromBs probBytes).layout (4 : BitVec 64).toNat)).toNat =
            prob.hdr.layout.litOff := by
          rw [hv.hdr_eq]; change (BitVec.ofNat 64 prob.hdr.layout.litOff).toNat = _
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        generalize glo : BitVec.ofNat 64
          (probSecOff (probHdrFromBs probBytes).layout (4 : BitVec 64).toNat) = litOffBv
        rw [glo] at hlitOff0; clear glo
        sym =>
          fsteps_nogrp
          · ftactic => -- op == SC_OP_INT_POS
              refine wp_ret_val_grp fun J hJ => ?_
              sym =>
                fsteps
                · tactic =>
                    apply hQ 1#64 (Or.inr rfl); intro _
                    have hopEq : UInt16.ofNat op.toNat = NodeOp.intPos.toUInt16 := by
                      apply u16_eq_of_toNat
                      have h1 : op = 4#64 := by assumption
                      rw [h1]; rfl
                    have hkInt : sr.kind = .int := sortKind_eq_int (hrkind.symm.trans (by
                      have h1 : rkind = 1#64 := by assumption
                      rw [h1]; rfl))
                    exact ⟨hleLit, Or.inl ⟨hopEq, hkInt⟩⟩
                · tactic => exact hret0
          · tactic => exact hret0 -- op == SC_OP_INT_NEG, rkind != SC_SORT_INT
          · ftactic => -- op == SC_OP_INT_NEG, rkind == SC_SORT_INT
              refine wp_loop_inv (ts := [i64])
                (fun (k, ()) ml => ml = mem ∧ k.toNat ≤ a1.toNat)
                (fun (k, ()) _ => a1.toNat - k.toNat)
                (fun J hJ => ?_) (fun J (k, ()) ml hk ih => ?_)
              · sym => fsteps; tactic => exact ⟨rfl, Nat.zero_le _⟩
              · rcases hk with ⟨rfl, hkle⟩
                sym =>
                  fsteps_nogrp
                  · fcall hRd64
                    ftactic =>
                      have hkLt : k.toNat < a1.toNat := by bv_omega
                      have hoff : (litOffBv + (a0 + k) * 8).toNat =
                          prob.hdr.layout.litOff + 8 * (a0.toNat + k.toNat) := by bv_omega
                      have hlimbEq : rd64Bv64 probBytes (litOffBv + (a0 + k) * 8).toNat =
                          (rd64Bs probBytes
                            (prob.hdr.layout.litOff + 8 * (a0.toNat + k.toNat))).toBitVec := by
                        rw [hoff]; rfl
                      generalize gl : rd64Bv64 probBytes (litOffBv + (a0 + k) * 8).toNat = limbBv
                      rw [gl] at hlimbEq; clear gl
                      sym =>
                        fsteps
                        · tactic =>
                            apply hQ 1#64 (Or.inr rfl); intro _
                            have hneBv : limbBv ≠ 0#64 := by assumption
                            have hne : rd64Bs probBytes
                                (prob.hdr.layout.litOff + 8 * (a0.toNat + k.toNat)) ≠ 0 := by
                              intro hz; apply hneBv
                              rw [hlimbEq, hz]; rfl
                            have hpos := decodeLimbsNat_pos_of_elem_ne hkLt
                              (hv.lit_get (a0.toNat + k.toNat) (by omega)) hne
                            have hopEq : UInt16.ofNat op.toNat = NodeOp.intNeg.toUInt16 := by
                              apply u16_eq_of_toNat
                              simp [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hop16]
                              have h1 : op = 5#64 := by assumption
                              rw [h1]; rfl
                            have hkInt : sr.kind = .int := sortKind_eq_int (by
                              have h1 : rkind = 1#64 := by assumption
                              rw [← hrkind, h1]; rfl)
                            exact ⟨hleLit, Or.inr (Or.inl ⟨hopEq, hkInt, hpos⟩)⟩
                        · tactic => bv_omega
                        · tactic => exact ⟨rfl, by bv_omega⟩
                  · tactic => exact hret0
          · ftactic => -- op == SC_OP_BV_LIT
              refine wp_ret_val_grp fun J hJ => ?_
              sym =>
                fsteps
                · tactic =>
                    apply hQ 1#64 (Or.inr rfl); intro _
                    have hopEq : UInt16.ofNat op.toNat = NodeOp.bvLit.toUInt16 := by
                      apply u16_eq_of_toNat
                      have h1 : op = 6#64 := by assumption
                      rw [h1]; rfl
                    have hkBv : sr.kind = .bv := sortKind_eq_bv (hrkind.symm.trans (by
                      have h1 : rkind = 3#64 := by assumption
                      rw [h1]; rfl))
                    exact ⟨hleLit, Or.inr (Or.inr (Or.inl ⟨hopEq, hkBv⟩))⟩
                · tactic => exact hret0
          · tactic => exact hret0 -- op == SC_OP_REAL_LIT, rkind != SC_SORT_REAL
          · tactic => -- op == SC_OP_REAL_LIT, a1 == 0
              apply hQ 1#64 (Or.inr rfl); intro _
              have hopEq : UInt16.ofNat op.toNat = NodeOp.realLit.toUInt16 := by
                apply u16_eq_of_toNat; simp [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hop16]
                have h1 : op = 62#64 := by assumption
                rw [h1]; rfl
              have hkReal : sr.kind = .real := (sortKind_of_toNat hrkind.symm).2.2.1 (by
                have h1 : rkind = 2#64 := by assumption
                rw [h1]; rfl)
              have ha10 : a1.toNat = 0 := by
                have h1 : a1 = 0#64 := by assumption
                rw [h1]; rfl
              have hex : (prob.lits.extract a0.toNat (a0.toNat + a1.toNat)).toList = [] := by
                rw [ha10, Nat.add_zero]; simp
              exact ⟨hleLit, Or.inr (Or.inr (Or.inr ⟨hopEq, hkReal, by rw [hex]; rfl⟩))⟩
          · -- op == SC_OP_REAL_LIT, a1 == 3 (64-bit reduced fraction)
            fcall hRd64
            fsteps_nogrp
            fcall hRd64
            fsteps_nogrp
            fcall hRd64
            fsteps_nogrp
            ftactic =>
              have hopEq : UInt16.ofNat op.toNat = NodeOp.realLit.toUInt16 := by
                apply u16_eq_of_toNat; simp [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hop16]
                have h1 : op = 62#64 := by assumption
                rw [h1]; rfl
              have hkReal : sr.kind = .real := (sortKind_of_toNat hrkind.symm).2.2.1 (by
                have h1 : rkind = 2#64 := by assumption
                rw [h1]; rfl)
              have ha13 : a1.toNat = 3 := by
                have h1 : a1 = 3#64 := by assumption
                rw [h1]; rfl
              have hoff0 : (litOffBv + a0 * 8).toNat =
                  prob.hdr.layout.litOff + 8 * a0.toNat := by bv_omega
              have hoff1 : (litOffBv + (a0 + 1) * 8).toNat =
                  prob.hdr.layout.litOff + 8 * (a0.toNat + 1) := by bv_omega
              have hoff2 : (litOffBv + (a0 + 2) * 8).toNat =
                  prob.hdr.layout.litOff + 8 * (a0.toNat + 2) := by bv_omega
              let hdr := rd64Bs probBytes (prob.hdr.layout.litOff + 8 * a0.toNat)
              let mag := rd64Bs probBytes (prob.hdr.layout.litOff + 8 * (a0.toNat + 1))
              let den := rd64Bs probBytes (prob.hdr.layout.litOff + 8 * (a0.toNat + 2))
              have hhdrEq : rd64Bv64 probBytes (litOffBv + a0 * 8).toNat = hdr.toBitVec := by
                rw [hoff0]; rfl
              have hmagEq : rd64Bv64 probBytes (litOffBv + (a0 + 1) * 8).toNat =
                  mag.toBitVec := by rw [hoff1]; rfl
              have hdenEq : rd64Bv64 probBytes (litOffBv + (a0 + 2) * 8).toNat =
                  den.toBitVec := by rw [hoff2]; rfl
              generalize ghdr : rd64Bv64 probBytes (litOffBv + a0 * 8).toNat = hdrBv
              generalize gmag : rd64Bv64 probBytes (litOffBv + (a0 + 1) * 8).toNat = magBv
              generalize gden : rd64Bv64 probBytes (litOffBv + (a0 + 2) * 8).toNat = denBv
              rw [ghdr] at hhdrEq; rw [gmag] at hmagEq; rw [gden] at hdenEq
              clear ghdr gmag gden
              have hl0 := hv.lit_get a0.toNat (by omega)
              have hl1 := hv.lit_get (a0.toNat + 1) (by omega)
              have hl2 := hv.lit_get (a0.toNat + 2) (by omega)
              refine wp_join_grp_mem (fun _ => True)
                (fun _ _ => by sym => fsteps; tactic => exact hret0)
                (fun Jr hJr => ?_)
              refine wp_join_grp_mem (fun _ => hdr = 2 ∨ hdr = 3)
                (fun _ hhdr => ?_) (fun Jh hJh => ?_)
              · sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hmagNe : mag ≠ 0 := by
                        intro hz; apply (by assumption : ¬ magBv = 0#64)
                        rw [hmagEq, hz]; rfl
                      have hdenNe : den ≠ 0 := by
                        intro hz; apply (by assumption : ¬ denBv = 0#64)
                        rw [hdenEq, hz]; rfl
                      have hmagN : magBv.toNat = mag.toNat := by
                        rw [hmagEq]; rfl
                      have hdenN : denBv.toNat = den.toNat := by
                        rw [hdenEq]; rfl
                      refine wp_loop_inv (ts := [i64, i64])
                        (fun (gx, gy, ()) ml => ml = mem ∧
                          Nat.gcd gx.toNat gy.toNat = Nat.gcd mag.toNat den.toNat)
                        (fun (_, gy, ()) _ => gy.toNat)
                        (fun Jg hJg => ?_) (fun Jg (gx, gy, ()) ml hg ihg => ?_)
                      · sym =>
                          fsteps
                          tactic => exact ⟨rfl, by rw [hmagN, hdenN]⟩
                      · rcases hg with ⟨rfl, hgcd⟩
                        sym =>
                          fsteps
                          · tactic =>
                              have hgyNe : gy ≠ 0#64 := by assumption
                              have hgyPos : 0 < gy.toNat := by bv_omega
                              change (gx % gy).toNat < gy.toNat
                              rw [BitVec.toNat_umod]
                              exact Nat.mod_lt _ hgyPos
                          · tactic =>
                              refine ⟨rfl, ?_⟩
                              change gy.toNat.gcd (gx % gy).toNat = mag.toNat.gcd den.toNat
                              rw [BitVec.toNat_umod, Nat.gcd_comm, ← Nat.gcd_rec,
                                Nat.gcd_comm, hgcd]
                          · tactic =>
                              have hgy0 : gy = 0#64 := by assumption
                              have hgcdG : gx.toNat = Nat.gcd mag.toNat den.toNat := by
                                rw [hgy0] at hgcd
                                simpa [Nat.gcd_zero_right] using hgcd
                              apply hQ 1#64 (Or.inr rfl); intro _
                              have hgx1 : gx = 1#64 := by assumption
                              have hcop : Nat.gcd mag.toNat den.toNat = 1 := by
                                rw [← hgcdG, hgx1]; rfl
                              have hmagPos : mag.toNat ≠ 0 := by
                                intro h0; apply hmagNe
                                exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
                              have hdenPos : den.toNat ≠ 0 := by
                                intro h0; apply hdenNe
                                exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
                              have hex : (prob.lits.extract a0.toNat
                                  (a0.toNat + a1.toNat)).toList = [hdr, mag, den] := by
                                rw [ha13]
                                apply List.ext_getElem (by simp; omega)
                                intro k hk1 hk2
                                have hk3 : k < 3 := by simpa using hk2
                                simp only [Array.getElem_toList, Array.getElem_extract]
                                match k with
                                | 0 =>
                                  simp only [Nat.add_zero]
                                  rw [Array.getElem?_eq_getElem
                                      (by omega : a0.toNat < prob.lits.size),
                                    Option.some.injEq] at hl0; exact hl0
                                | 1 =>
                                  rw [Array.getElem?_eq_getElem
                                      (by omega : a0.toNat + 1 < prob.lits.size),
                                    Option.some.injEq] at hl1; exact hl1
                                | 2 =>
                                  rw [Array.getElem?_eq_getElem
                                      (by omega : a0.toNat + 2 < prob.lits.size),
                                    Option.some.injEq] at hl2; exact hl2
                              refine ⟨hleLit, Or.inr (Or.inr (Or.inr ⟨hopEq, hkReal, ?_⟩))⟩
                              rw [hex]
                              rcases hhdr with h2 | h3
                              · rw [h2]
                                simp [limbsToRat?, splitAtExact, splitAtExactLoop,
                                  nonZeroTopLimbB, limbsToNat, hmagNe, hdenNe,
                                  hmagPos, hdenPos, hcop]
                              · rw [h3]
                                simp [limbsToRat?, splitAtExact, splitAtExactLoop,
                                  nonZeroTopLimbB, limbsToNat, hmagNe, hdenNe,
                                  hmagPos, hdenPos, hcop]
                          · tactic => exact trivial
                  · tactic => exact trivial
                  · tactic => exact trivial
              · sym =>
                  fsteps
                  · tactic =>
                      left; apply UInt64.eq_of_toBitVec_eq
                      have h1 : hdrBv = 2#64 := by assumption
                      rw [← hhdrEq, h1]; rfl
                  · tactic =>
                      right; apply UInt64.eq_of_toBitVec_eq
                      have h1 : hdrBv = 3#64 := by assumption
                      rw [← hhdrEq, h1]; rfl
                  · tactic => exact trivial
          · ftactic => -- op == SC_OP_REAL_LIT, a1 != 0 && a1 != 3: if (a1 > 3) ... return 0;
              refine wp_join_grp_mem (fun _ => True)
                (fun _ _ => by sym => fsteps; tactic => exact hret0)
                (fun Jr hJr => ?_)
              sym =>
                fsteps_nogrp
                · fcall hRd64
                  fsteps_nogrp
                  fcall hRd64
                  fsteps_nogrp
                  fcall hRd64
                  fsteps_nogrp
                  ftactic =>
                    have hopEq : UInt16.ofNat op.toNat = NodeOp.realLit.toUInt16 := by
                      apply u16_eq_of_toNat
                      simp [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hop16]
                      have h1 : op = 62#64 := by assumption
                      rw [h1]; rfl
                    have hkReal : sr.kind = .real := (sortKind_of_toNat hrkind.symm).2.2.1 (by
                      have h1 : rkind = 2#64 := by assumption
                      rw [h1]; rfl)
                    have ha1Gt3 : 3 < a1.toNat := by bv_omega
                    have hplen : (a1 - 2#64).toNat = a1.toNat - 2 := by bv_omega
                    have hoff0 : (litOffBv + a0 * 8).toNat =
                        prob.hdr.layout.litOff + 8 * a0.toNat := by bv_omega
                    have hoffT : (litOffBv + (a0 + (a1 - 2)) * 8).toNat =
                        prob.hdr.layout.litOff + 8 * (a0.toNat + (a1.toNat - 2)) := by bv_omega
                    have hoffD : (litOffBv + (a0 + (a1 - 2) + 1) * 8).toNat =
                        prob.hdr.layout.litOff + 8 * (a0.toNat + (a1.toNat - 2) + 1) := by
                      bv_omega
                    let hdr := rd64Bs probBytes (prob.hdr.layout.litOff + 8 * a0.toNat)
                    let top := rd64Bs probBytes
                      (prob.hdr.layout.litOff + 8 * (a0.toNat + (a1.toNat - 2)))
                    let den := rd64Bs probBytes
                      (prob.hdr.layout.litOff + 8 * (a0.toNat + (a1.toNat - 2) + 1))
                    have hhdrEq : rd64Bv64 probBytes (litOffBv + a0 * 8).toNat =
                        hdr.toBitVec := by rw [hoff0]; rfl
                    have htopEq : rd64Bv64 probBytes (litOffBv + (a0 + (a1 - 2)) * 8).toNat =
                        top.toBitVec := by rw [hoffT]; rfl
                    have hdenEq : rd64Bv64 probBytes
                        (litOffBv + (a0 + (a1 - 2) + 1) * 8).toNat =
                        den.toBitVec := by rw [hoffD]; rfl
                    generalize ghdr : rd64Bv64 probBytes (litOffBv + a0 * 8).toNat = hdrBv
                    generalize gtop : rd64Bv64 probBytes
                      (litOffBv + (a0 + (a1 - 2)) * 8).toNat = topBv
                    generalize gden : rd64Bv64 probBytes
                      (litOffBv + (a0 + (a1 - 2) + 1) * 8).toNat = denBv
                    rw [ghdr] at hhdrEq; rw [gtop] at htopEq; rw [gden] at hdenEq
                    clear ghdr gtop gden
                    have hl0 := hv.lit_get a0.toNat (by omega)
                    have hlT := hv.lit_get (a0.toNat + (a1.toNat - 2)) (by omega)
                    have hlD := hv.lit_get (a0.toNat + (a1.toNat - 2) + 1) (by omega)
                    refine wp_join_grp_mem (fun _ =>
                      hdr = UInt64.ofNat (a1.toNat - 2) <<< 1 ∨
                      hdr = (UInt64.ofNat (a1.toNat - 2) <<< 1) ||| 1)
                      (fun _ hhdr => ?_) (fun Jh hJh => ?_)
                    · sym =>
                        fsteps
                        · tactic =>
                            apply hQ 1#64 (Or.inr rfl); intro _
                            have htopNe : top ≠ 0 := by
                              intro hz; apply (by assumption : ¬ topBv = 0#64)
                              rw [htopEq, hz]; rfl
                            have hden1 : den = 1 := by
                              apply UInt64.eq_of_toBitVec_eq
                              rw [← hdenEq, (by assumption : denBv = 1#64)]; rfl
                            let pLimbs := (prob.lits.extract (a0.toNat + 1)
                              (a0.toNat + 1 + (a1.toNat - 2))).toList
                            have hpLen : pLimbs.length = a1.toNat - 2 := by
                              simp [pLimbs]; omega
                            have hex : (prob.lits.extract a0.toNat
                                (a0.toNat + a1.toNat)).toList = hdr :: (pLimbs ++ [1]) := by
                              apply List.ext_getElem (by simp [hpLen]; omega)
                              intro k hk1 hk2
                              cases k with
                              | zero =>
                                simp only [Array.getElem_toList, Array.getElem_extract,
                                  Nat.add_zero, List.getElem_cons_zero]
                                rw [Array.getElem?_eq_getElem
                                    (by omega : a0.toNat < prob.lits.size),
                                  Option.some.injEq] at hl0; exact hl0
                              | succ j =>
                                simp only [Array.getElem_toList, Array.getElem_extract,
                                  List.getElem_cons_succ]
                                by_cases hj : j < pLimbs.length
                                · rw [List.getElem_append_left hj]
                                  simp only [pLimbs, Array.getElem_toList,
                                    Array.getElem_extract]
                                  congr 1; omega
                                · rw [List.getElem_append_right (by omega)]
                                  have hjEq : j = a1.toNat - 2 := by simp at hk1; omega
                                  simp only [hjEq, hpLen, Nat.sub_self,
                                    List.getElem_cons_zero]
                                  refine Eq.trans
                                    (b := prob.lits[a0.toNat + (a1.toNat - 2) + 1]'(by omega))
                                    (getElem_congr_idx (by omega)) ?_
                                  rw [Array.getElem?_eq_getElem
                                      (by omega : a0.toNat + (a1.toNat - 2) + 1 < prob.lits.size),
                                    Option.some.injEq] at hlD
                                  rw [hlD]; exact hden1
                            have hlast : pLimbs.getLast? = some top := by
                              rw [List.getLast?_eq_getElem?]
                              have hidx : pLimbs.length - 1 < pLimbs.length := by omega
                              rw [List.getElem?_eq_getElem hidx, Option.some.injEq]
                              simp only [pLimbs, Array.getElem_toList, Array.getElem_extract]
                              have hlenE : (prob.lits.extract (a0.toNat + 1)
                                  (a0.toNat + 1 + (a1.toNat - 2))).toList.length = a1.toNat - 2 :=
                                hpLen
                              refine Eq.trans (b := prob.lits[a0.toNat + (a1.toNat - 2)]'(by omega))
                                (getElem_congr_idx (by omega)) ?_
                              rw [Array.getElem?_eq_getElem
                                  (by omega : a0.toNat + (a1.toNat - 2) < prob.lits.size),
                                Option.some.injEq] at hlT; exact hlT
                            refine ⟨hleLit, Or.inr (Or.inr (Or.inr ⟨hopEq, hkReal, ?_⟩))⟩
                            rw [hex]
                            exact limbsToRat?_multi_den1 (by omega) (by omega)
                              (by rwa [hpLen]) hlast htopNe
                        · tactic => exact trivial
                        · tactic => exact trivial
                    · sym =>
                        fsteps
                        · tactic =>
                            left; apply UInt64.eq_of_toBitVec_eq
                            have h1 : hdrBv = (a1 - 2#64) <<< 1#64 := by assumption
                            have hsub : a1 - 2#64 = (UInt64.ofNat (a1.toNat - 2)).toBitVec := by
                              apply BitVec.eq_of_toNat_eq
                              rw [hplen]
                              change a1.toNat - 2 = (UInt64.ofNat (a1.toNat - 2)).toNat
                              rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
                            rw [← hhdrEq, h1, hsub, UInt64.toBitVec_shiftLeft]
                            change _ <<< 1#64 = _ <<< (1#64 % 64)
                            rw [show (1#64 % 64 : BitVec 64) = 1#64 by decide]
                        · tactic =>
                            right; apply UInt64.eq_of_toBitVec_eq
                            have h1 : hdrBv = ((a1 - 2#64) <<< 1#64) ||| 1#64 := by assumption
                            have hsub : a1 - 2#64 = (UInt64.ofNat (a1.toNat - 2)).toBitVec := by
                              apply BitVec.eq_of_toNat_eq
                              rw [hplen]
                              change a1.toNat - 2 = (UInt64.ofNat (a1.toNat - 2)).toNat
                              rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
                            rw [← hhdrEq, h1, hsub, UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft]
                            change (_ <<< 1#64) ||| 1#64 = (_ <<< (1#64 % 64)) ||| 1#64
                            rw [show (1#64 % 64 : BitVec 64) = 1#64 by decide]
                        · tactic => exact trivial
                · tactic => exact trivial
          · tactic => exact hret0 -- other op

/-- `sc_check_binder_pool` satisfies `scCheckBinderPoolSpec`. -/
theorem sc_check_binder_pool_wp (Γ : Env) (hRd32 : Γ.Has "sc_rd32" scRd32Spec) :
    ∀ xs m Q X, scCheckBinderPoolSpec xs m Q X →
      Func.wp Γ sc_check_binder_pool_body xs m Q X := by
  rintro ⟨probPtr, symOff, nodeOff, poolOff, a0, nv, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hso, hno, hpo, hplLe, hallN, hQ⟩
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 : probBytes.length < 2 ^ 60 := hv.len_lt
  have hlen64 : 64 ≤ probBytes.length := hv.len_64
  have hny : (rd32Bs probBytes 12).toNat = prob.syms.size := hv.nSyms_eq
  have hsb := hv.sym_bound
  have hnb := hv.node_bound
  have hpb := hv.pool_bound
  unfold Func.wp sc_check_binder_pool_body
  sym =>
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    ftactic =>
      have hnyBv : (rd32Bv64 probBytes (12 : BitVec 64).toNat).toNat = prob.syms.size := by
        rw [rd32Bv64_toNat]; exact hny
      generalize gny : rd32Bv64 probBytes (12 : BitVec 64).toNat = nSymsBv
      rw [gny] at hnyBv; clear gny
      refine wp_loop_inv (ts := [i64])
        (fun (k, ()) ml =>
          ml = mem ∧ k.toNat ≤ nv.toNat ∧
          ∀ j < k.toNat, ∃ vtid, prob.pool[a0.toNat + j]? = some vtid ∧
            ∃ vn, prob.nodes[vtid.toNat]? = some vn ∧
              vn.ar = .symRef ∧ vn.op = NodeOp.symRef.toUInt16 ∧ vn.a1 = 0 ∧
              ∃ srec, prob.syms[vn.a0.toNat]? = some srec ∧
                srec.kind = .varSym ∧ srec.arity = 0 ∧ srec.retSort = vn.sortId)
        (fun (k, ()) _ => nv.toNat - k.toNat)
        (fun J hJ => ?_) (fun J (k, ()) ml hk ih => ?_)
      · sym =>
          fsteps
          tactic => exact ⟨rfl, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
      · rcases hk with ⟨rfl, hkle, hprev⟩
        sym =>
          fsteps_nogrp
          · fcall hRd32
            fsteps_nogrp
            ftactic =>
              have hkLt : k.toNat < nv.toNat := by bv_omega
              obtain ⟨vtid, hvtid, hvtidLt⟩ := hallN k.toNat hkLt
              have hpoff : (poolOff + (a0 + k) * 4).toNat =
                  prob.hdr.layout.poolOff + 4 * (a0.toNat + k.toNat) := by bv_omega
              have hvtidEq : (rd32Bv64 probBytes (poolOff + (a0 + k) * 4).toNat).toNat =
                  vtid.toNat := by
                have hp := hv.pool_get (a0.toNat + k.toNat) (by omega)
                rw [hvtid, Option.some.injEq] at hp
                rw [hpoff, rd32Bv64_toNat, hp]
              generalize gv : rd32Bv64 probBytes (poolOff + (a0 + k) * 4).toNat = vtidBv
              rw [gv] at hvtidEq; clear gv
              sym =>
                fcall hRd32
                fsteps_nogrp
                fcall hRd32
                fsteps_nogrp
                fcall hRd32
                fsteps_nogrp
                fcall hRd32
                ftactic =>
                  obtain ⟨vn, hvn, hva0, hva1, hvop, hvar, hvsid⟩ :=
                    hv.node_get vtid.toNat hvtidLt
                  have hr0 : (nodeOff + vtidBv * 16).toNat =
                      prob.hdr.layout.nodeOff + 16 * vtid.toNat := by bv_omega
                  have hr4 : (nodeOff + vtidBv * 16 + 4).toNat =
                      prob.hdr.layout.nodeOff + 16 * vtid.toNat + 4 := by bv_omega
                  have hr8 : (nodeOff + vtidBv * 16 + 8).toNat =
                      prob.hdr.layout.nodeOff + 16 * vtid.toNat + 8 := by bv_omega
                  have hr12 : (nodeOff + vtidBv * 16 + 12).toNat =
                      prob.hdr.layout.nodeOff + 16 * vtid.toNat + 12 := by bv_omega
                  have hvsymEq : (rd32Bv64 probBytes (nodeOff + vtidBv * 16).toNat).toNat =
                      vn.a0.toNat := by rw [rd32Bv64_toNat, hr0, hva0]
                  have hva1Eq : (rd32Bv64 probBytes (nodeOff + vtidBv * 16 + 4).toNat).toNat =
                      vn.a1.toNat := by rw [rd32Bv64_toNat, hr4, hva1]
                  have hvopEq : (rd32Bv64 probBytes (nodeOff + vtidBv * 16 + 8).toNat &&&
                      65535#64).toNat = vn.op.toNat := by
                    rw [rd32Bv64_and_65535_toNat, hr8, hvop]
                  have hvarEq : (rd32Bv64 probBytes (nodeOff + vtidBv * 16 + 8).toNat >>>
                      (16 : BitVec 64)).toNat = vn.ar.toUInt16.toNat := by
                    rw [rd32Bv64_shr16_toNat, hr8, hvar]
                  have hvsidEq : (rd32Bv64 probBytes (nodeOff + vtidBv * 16 + 12).toNat).toNat =
                      vn.sortId.toNat := by rw [rd32Bv64_toNat, hr12, hvsid]
                  generalize gvs : rd32Bv64 probBytes (nodeOff + vtidBv * 16).toNat = vsymBv
                  generalize gva1 : rd32Bv64 probBytes (nodeOff + vtidBv * 16 + 4).toNat = va1Bv
                  generalize gvw2 : rd32Bv64 probBytes (nodeOff + vtidBv * 16 + 8).toNat = vw2Bv
                  generalize gvsi : rd32Bv64 probBytes (nodeOff + vtidBv * 16 + 12).toNat = vsidBv
                  rw [gvs] at hvsymEq; rw [gva1] at hva1Eq
                  rw [gvw2] at hvopEq hvarEq; rw [gvsi] at hvsidEq
                  clear gvs gva1 gvw2 gvsi hr0 hr4 hr8 hr12
                  sym =>
                    fsteps_nogrp
                    · tactic => exact hret0
                    · tactic => exact hret0
                    · tactic => exact hret0
                    · tactic => exact hret0
                    · ftactic =>
                        have hvsymLt : vn.a0.toNat < prob.syms.size := by bv_omega
                        have hvnAr : vn.ar = .symRef :=
                          arityCode_eq_symRef_of_shr16 hvarEq (by assumption)
                        have hvnOp : vn.op = NodeOp.symRef.toUInt16 := by
                          apply u16_eq_of_toNat
                          have h1 : vw2Bv &&& 65535#64 = 0#64 := by assumption
                          rw [← hvopEq, h1]; rfl
                        have hvnA1 : vn.a1 = 0 := by
                          apply u32_eq_of_toNat
                          have h1 : va1Bv = 0#64 := by assumption
                          rw [← hva1Eq, h1]; rfl
                        obtain ⟨srec, hsrec, hsk, hsar, hsret, _⟩ := hv.sym_get vn.a0.toNat hvsymLt
                        sym =>
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          ftactic =>
                            have hsr4 : (symOff + vsymBv * 16 + 4).toNat =
                                prob.hdr.layout.symOff + 16 * vn.a0.toNat + 4 := by bv_omega
                            have hsr8 : (symOff + vsymBv * 16 + 8).toNat =
                                prob.hdr.layout.symOff + 16 * vn.a0.toNat + 8 := by bv_omega
                            have hskEq : (rd32Bv64 probBytes (symOff + vsymBv * 16 + 4).toNat &&&
                                255#64).toNat = srec.kind.toUInt8.toNat := by
                              rw [rd32Bv64_and_255_toNat, hsr4, hsk]
                            have hsarEq : (rd32Bv64 probBytes (symOff + vsymBv * 16 + 4).toNat >>>
                                (8 : BitVec 64)).toNat = srec.arity.toNat := by
                              rw [rd32Bv64_shr8_toNat, hsr4, hsar]
                            have hsretEq :
                                (rd32Bv64 probBytes (symOff + vsymBv * 16 + 8).toNat).toNat =
                                  srec.retSort.toNat := by rw [rd32Bv64_toNat, hsr8, hsret]
                            generalize gvsw1 :
                              rd32Bv64 probBytes (symOff + vsymBv * 16 + 4).toNat = vsw1Bv
                            generalize gvret :
                              rd32Bv64 probBytes (symOff + vsymBv * 16 + 8).toNat = vretBv
                            rw [gvsw1] at hskEq hsarEq; rw [gvret] at hsretEq
                            clear gvsw1 gvret hsr4 hsr8
                            sym =>
                              fsteps
                              · tactic => exact hret0
                              · tactic => exact hret0
                              · tactic => exact hret0
                              · tactic => bv_omega
                              · tactic =>
                                  have hsKind : srec.kind = .varSym :=
                                    (symKind_of_toNat (n := 1) (by
                                      have h1 : vsw1Bv &&& 255#64 = 1#64 := by assumption
                                      rw [← hskEq, h1]; rfl)).mp rfl
                                  have hsAr0 : srec.arity = 0 := by
                                    apply u32_eq_of_toNat
                                    have h1 : vsw1Bv >>> (8 : BitVec 64) = 0#64 := by assumption
                                    rw [← hsarEq, h1]; rfl
                                  have hsRetEq : srec.retSort = vn.sortId := by
                                    apply u32_eq_of_toNat
                                    have h1 : vretBv = vsidBv := by assumption
                                    rw [← hsretEq, h1, hvsidEq]
                                  have hk1 : (k + 1).toNat = k.toNat + 1 := by bv_omega
                                  refine ⟨rfl, by omega, fun j hj => ?_⟩
                                  rw [hk1] at hj
                                  by_cases hjk : j < k.toNat
                                  · exact hprev j hjk
                                  · have hjeq : j = k.toNat := by omega
                                    subst hjeq
                                    exact ⟨vtid, hvtid, vn, hvn, hvnAr, hvnOp, hvnA1,
                                      srec, hsrec, hsKind, hsAr0, hsRetEq⟩
          · tactic =>
              refine hQ 1#64 (Or.inr rfl) fun _ => ?_
              have hkeq : k.toNat = nv.toNat := by bv_omega
              rw [hkeq] at hprev; exact hprev

/-- `sc_check_dt_tester_sym` satisfies `scCheckDtTesterSymSpec`. -/
theorem sc_check_dt_tester_sym_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hIds : Γ.Has "sc_validate_ids_lt" scValidateIdsLtSpec) :
    ∀ xs m Q X, scCheckDtTesterSymSpec xs m Q X →
      Func.wp Γ sc_check_dt_tester_sym_body xs m Q X := by
  rintro ⟨probPtr, symOff, poolOff, a1, ⟨⟩⟩ mem Q X
    ⟨prob, probBytes, R, hm, hprob, hso, hpo, hQ⟩
  have hv := ProbWireView.of_decode hprob
  have hret0 : Q (0#64, ()) mem := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hlen60 : probBytes.length < 2 ^ 60 := hv.len_lt
  have hlen64 : 64 ≤ probBytes.length := hv.len_64
  have hnsBv : (rd32Bv64 probBytes (8 : BitVec 64).toNat).toNat = prob.sorts.size := by
    rw [rd32Bv64_toNat]; exact hv.nSorts_eq
  have hnyBv : (rd32Bv64 probBytes (12 : BitVec 64).toNat).toNat = prob.syms.size := by
    rw [rd32Bv64_toNat]; exact hv.nSyms_eq
  have hnpBv : (rd32Bv64 probBytes (20 : BitVec 64).toNat).toNat = prob.pool.size := by
    rw [rd32Bv64_toNat]; exact hv.nPool_eq
  have hsb := hv.sym_bound
  have hpb := hv.pool_bound
  unfold Func.wp sc_check_dt_tester_sym_body
  sym =>
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    fcall hRd32
    fsteps_nogrp
    · tactic => exact hret0
    · fcall hRd32
      fsteps_nogrp
      fcall hRd32
      fsteps_nogrp
      fcall hRd32
      ftactic =>
        have ha1Lt : a1.toNat < prob.syms.size := by bv_omega
        obtain ⟨dsym, hdsym, _, hsar, hsret, hspoff⟩ := hv.sym_get a1.toNat ha1Lt
        have hr4 : (symOff + a1 * 16 + 4).toNat =
            prob.hdr.layout.symOff + 16 * a1.toNat + 4 := by bv_omega
        have hr8 : (symOff + a1 * 16 + 8).toNat =
            prob.hdr.layout.symOff + 16 * a1.toNat + 8 := by bv_omega
        have hr12 : (symOff + a1 * 16 + 12).toNat =
            prob.hdr.layout.symOff + 16 * a1.toNat + 12 := by bv_omega
        generalize gsw1 : rd32Bv64 probBytes (symOff + a1 * 16 + 4).toNat = sw1Bv
        generalize gsret : rd32Bv64 probBytes (symOff + a1 * 16 + 8).toNat = sretBv
        generalize gspoff : rd32Bv64 probBytes (symOff + a1 * 16 + 12).toNat = spoffBv
        have harEq : (sw1Bv >>> (8 : Nat)).toNat = dsym.arity.toNat := by
          rw [← gsw1]
          change (rd32Bv64 probBytes (symOff + a1 * 16 + 4).toNat >>> (8 : BitVec 64)).toNat = _
          rw [rd32Bv64_shr8_toNat, hr4, hsar]
        have hretEq : sretBv.toNat = dsym.retSort.toNat := by
          rw [← gsret, rd32Bv64_toNat, hr8, hsret]
        have hpoffEq : spoffBv.toNat = dsym.argPoolOff.toNat := by
          rw [← gspoff, rd32Bv64_toNat, hr12, hspoff]
        clear gsw1 gsret gspoff hr4 hr8 hr12
        have hsw1Div : sw1Bv.toNat / (2 ^ (8 : Nat)) = dsym.arity.toNat := by
          rw [← harEq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        sym =>
          fsteps_nogrp
          · tactic => exact hret0
          · tactic => exact hret0
          · tactic => exact hret0
          · fcall hIds
            rename_i rcIds hrc01 hrcOk
            fsteps
            tactic =>
              refine hQ rcIds hrc01 fun hrc1 => ?_
              have hretLt : dsym.retSort.toNat < prob.sorts.size := by bv_omega
              have hsubLe : (sw1Bv >>> (8 : Nat)).toNat ≤
                  (rd32Bv64 probBytes (20 : BitVec 64).toNat - spoffBv).toNat := by
                have h2 : ¬ (2 ^ 64 - spoffBv.toNat +
                    (rd32Bv64 probBytes (20 : BitVec 64).toNat).toNat) % 2 ^ 64 <
                    (sw1Bv >>> (8 : Nat)).toNat := by assumption
                have h3 : (rd32Bv64 probBytes (20 : BitVec 64).toNat - spoffBv).toNat =
                    (2 ^ 64 - spoffBv.toNat +
                      (rd32Bv64 probBytes (20 : BitVec 64).toNat).toNat) % 2 ^ 64 := by bv_omega
                omega
              rw [harEq] at hsubLe
              have hplLe : dsym.argPoolOff.toNat + dsym.arity.toNat ≤ prob.pool.size := by bv_omega
              have hpoff : (poolOff + spoffBv * 4).toNat =
                  prob.hdr.layout.poolOff + 4 * dsym.argPoolOff.toNat := by bv_omega
              have hall := hrcOk hrc1
              refine ⟨dsym, hdsym, hretLt, hplLe, fun k hk => ?_⟩
              have hlt := hall k (by rw [harEq]; exact hk)
              rw [hpoff, hnsBv] at hlt
              rw [show prob.hdr.layout.poolOff + 4 * dsym.argPoolOff.toNat + 4 * k =
                prob.hdr.layout.poolOff + 4 * (dsym.argPoolOff.toNat + k) by omega] at hlt
              exact ⟨_, hv.pool_get (dsym.argPoolOff.toNat + k) (by omega), hlt⟩

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
