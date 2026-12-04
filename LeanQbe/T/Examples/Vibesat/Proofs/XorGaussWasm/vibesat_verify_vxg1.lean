/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vibesat_verify_vxg1
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd32
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd8
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_expected_mask
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_check_base_recs
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_check_clause_evs
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_check_bin_evs
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_check_deriv_steps
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.DerivLoops
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.DerivSrcs
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.VerifyLoops
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb

/-!
# WP Proof of `vibesat_verify_vxg1` (`Vibesat.Proofs.XorGaussWasm.vibesat_verify_vxg1`)

Proves `vibesat_verify_vxg1_wp` against `vibesatVerifyVxg1Spec` for
`Src.XorGaussWasm.Part2.vibesat_verify_vxg1_body` using `VerifyLoops.vg_verify_main_body_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
open Kraken.Bedrock2.Test

private theorem bv64_add_off (a : BitVec 64) (k : Nat) (hk : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk]

public theorem vibesat_verify_vxg1_wp (Γ : Env)
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hExp : Γ.Has "vg_expected_mask" vgExpectedMaskSpec)
    (hBase : Γ.Has "vg_check_base_recs" vgCheckBaseRecsSpec)
    (hCev : Γ.Has "vg_check_clause_evs" vgCheckClauseEvsSpec)
    (hBev : Γ.Has "vg_check_bin_evs" vgCheckBinEvsSpec)
    (hDeriv : Γ.Has "vg_check_deriv_steps" vgCheckDerivStepsSpec)
    (a : Tup Val [i64, i64, i64, i64, i32]) (m : Mem 64)
    (Q : Post [i32, i64, i32]) (X : XPost) (hPre : vibesatVerifyVxg1Spec a m Q X) :
    Func.wp Γ Part2.vibesat_verify_vxg1_body a m Q X := by
  rcases a with ⟨hp, memBase, memBytes, outOff, outLen, ⟨⟩⟩
  rcases hPre with ⟨F0, F_cur, h, ext, vs, memCap, R, hx, hBytesCap, hBytes32,
    hOutOff32, hm, hPost⟩
  unfold Func.wp Part2.vibesat_verify_vxg1_body
  c0_hfast_nogrp
  · exact hPost 0#32 0#64 0#32 m (Or.inl rfl) (fun _ => hm) (fun hne => absurd rfl hne)
  · exact hPost 0#32 0#64 0#32 m (Or.inl rfl) (fun _ => hm) (fun hne => absurd rfl hne)
  · have houtLen32 : 32 ≤ outLen.toNat := by
      have hbv : ¬outLen < 32#32 := by assumption
      have h32 : 32 < 2 ^ 32 := by decide
      simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32, Nat.not_lt] at hbv
      exact hbv
    have houtIn : outOff.toNat + outLen.toNat ≤ memBytes.toNat := by
      have hbv : ¬memBytes < outOff + outLen.setWidth 64 := by assumption
      have hout32 : outLen.toNat < 2 ^ 64 := Nat.lt_trans outLen.isLt (by decide)
      have hsum64 : outOff.toNat + outLen.toNat < 2 ^ 64 := by omega
      simp only [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt hout32, Nat.mod_eq_of_lt hsum64, Nat.not_lt] at hbv
      exact hbv
    have hsplit : region memBase memCap.toNat =
        region memBase memBytes.toNat ⋆
          region (memBase + BitVec.ofNat 64 memBytes.toNat)
            (memCap.toNat - memBytes.toNat) := by
      have hs := region_split (a := memBase) (n1 := memBytes.toNat)
        (n2 := memCap.toNat - memBytes.toNat) (by have := memCap.isLt; omega)
      rwa [Nat.add_sub_of_le hBytesCap] at hs
    let Rtail :=
      region (memBase + BitVec.ofNat 64 memBytes.toNat) (memCap.toNat - memBytes.toNat) ⋆ R
    have hmSplit : (region memBase memBytes.toNat ⋆ (SearchPrepMem hp h ext vs ⋆ Rtail)) m := by
      rw [hsplit] at hm
      dsimp only [Rtail]
      exact sep_cast hm (by ac_rfl)
    obtain ⟨wmem0, hw0Len, hm0⟩ := region_sep_elim hmSplit
    have hm0' : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem0 ⋆ Rtail) m :=
      sep_cast hm0 (by ac_rfl)
    have hw0_lt64 : wmem0.length < 2 ^ 64 := by omega
    have hFail : ∀ wmem' m', wmem'.length = memBytes.toNat →
        (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ Rtail) m' →
        Q (0#32, 0#64, 0#32, ()) m' := by
      intro wmem' m' hw' hm'
      refine hPost 0#32 0#64 0#32 m' (Or.inl rfl) (fun _ => ?_) (fun hne => absurd rfl hne)
      have hm1 : (wasmMemBytes memBase wmem' ⋆ (SearchPrepMem hp h ext vs ⋆ Rtail)) m' :=
        sep_cast hm' (by ac_rfl)
      have hm2 := bytes_to_region hw' hm1
      rw [hsplit]
      dsimp only [Rtail] at hm2
      exact sep_cast hm2 (by ac_rfl)
    have hPostBytes : ∀ res stepOffAddr nSteps m',
        res = 0#32 ∨ res = 1#32 ∨ res = 2#32 →
        (res = 0#32 → (SearchPrepMem hp h ext vs ⋆ region memBase memBytes.toNat ⋆ Rtail) m') →
        (res ≠ 0#32 → ∃ wmem, wmem.length = memBytes.toNat ∧
          (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ Rtail) m' ∧
          (res = 2#32 → (cnfOfClauses F_cur).Unsat) ∧
          (nSteps.toNat = 0 ∨ ∃ off, stepOffAddr = memBase + BitVec.ofNat 64 off ∧
            CommitStepTableOk wmem memBytes.toNat off nSteps.toNat F_cur
              h.cur_vars.toNat)) →
        Q (res, stepOffAddr, nSteps, ()) m' := by
      intro res stepOffAddr nSteps m' hres h0 hnz
      refine hPost res stepOffAddr nSteps m' hres ?_ ?_
      · intro hr0
        have hm0_r := h0 hr0
        rw [hsplit]
        dsimp only [Rtail] at hm0_r
        exact sep_cast hm0_r (by ac_rfl)
      · intro hrne
        rcases hnz hrne with ⟨wmemB, hwBLen, hmB, hUnsat, hCmt⟩
        dsimp only [Rtail, wasmMemBytes] at hmB
        have hmTail :
            (region (memBase + BitVec.ofNat 64 memBytes.toNat)
                (memCap.toNat - memBytes.toNat) ⋆
              (bytes memBase wmemB ⋆ SearchPrepMem hp h ext vs ⋆ R)) m' :=
          sep_cast hmB (by ac_rfl)
        obtain ⟨wmemT, hwTLen, hmT⟩ := region_sep_elim hmTail
        have hmBT : ((bytes memBase wmemB ⋆
              bytes (memBase + BitVec.ofNat 64 wmemB.length) wmemT) ⋆
            (SearchPrepMem hp h ext vs ⋆ R)) m' := by
          rw [hwBLen]
          dsimp only [bytes] at hmT ⊢
          exact sep_cast hmT (by ac_rfl)
        have hlenFull : (wmemB ++ wmemT).length = memCap.toNat := by
          rw [List.length_append, hwBLen, hwTLen]; omega
        have hmFull :
            (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase (wmemB ++ wmemT) ⋆ R) m' := by
          have hmApp := sep_mono (P' := bytes memBase (wmemB ++ wmemT))
            (fun _ hb => bytes_append_elim (by have := memCap.isLt; omega) hb) hmBT
          dsimp only [wasmMemBytes]
          exact sep_cast hmApp (by ac_rfl)
        refine ⟨wmemB ++ wmemT, hlenFull, hmFull, hUnsat, ?_⟩
        rcases hCmt with hz | ⟨off, rfl, hTab⟩
        · exact Or.inl hz
        · exact Or.inr ⟨off, rfl, commitStepTableOk_append hlenFull (by omega)
            (hwBLen ▸ hTab)⟩
    have hout_fit : ∀ k, k + 4 ≤ 32 → outOff.toNat + k + 4 ≤ wmem0.length := fun k hk => by
      omega
    have houtOff_eq : outOff = BitVec.ofNat 64 outOff.toNat := (bv64_ofNat_toNat_id outOff).symm
    c0_hcall hRd32
    refine ⟨wmem0, SearchPrepMem hp h ext vs ⋆ Rtail,
      by rw [hw0Len]; exact Nat.le_trans (by omega) houtIn, hw0_lt64,
      sep_cast hm0' (by ac_rfl), ?_⟩
    sym =>
      fsteps_nogrp
      · ftactic => exact hFail wmem0 m hw0Len hm0'
      · ftactic =>
          have hMagic : rdU32At wmem0 outOff.toNat = vxgMagic := hc
          have h4_eq : memBase + outOff + (4 : BitVec 64) =
              memBase + BitVec.ofNat 64 (outOff.toNat + 4) := by
            rw [houtOff_eq, bv64_add_base_eq, show ((4 : BitVec 64)).toNat = 4 from rfl,
              ← houtOff_eq]
          have hld_ver := load_wmem_u16_at (memBase := memBase) (wmem := wmem0)
            (off := outOff.toNat + 4) (R := SearchPrepMem hp h ext vs ⋆ Rtail)
            (by omega) hw0_lt64 rfl (sep_cast hm0' (by ac_rfl))
          rw [h4_eq, wp_load]
          refine ⟨BitVec.ofNat 16 (rdU16At wmem0 (outOff.toNat + 4)).toNat, hld_ver, ?_⟩
          sym =>
            fsteps_nogrp
            ftactic =>
              have h6_eq : memBase + outOff + (6 : BitVec 64) =
                  memBase + BitVec.ofNat 64 (outOff.toNat + 6) := by
                rw [houtOff_eq, bv64_add_base_eq, show ((6 : BitVec 64)).toNat = 6 from rfl,
                  ← houtOff_eq]
              have hld_flg := load_wmem_u16_at (memBase := memBase) (wmem := wmem0)
                (off := outOff.toNat + 6) (R := SearchPrepMem hp h ext vs ⋆ Rtail)
                (by omega) hw0_lt64 rfl (sep_cast hm0' (by ac_rfl))
              rw [h6_eq, wp_load]
              refine ⟨BitVec.ofNat 16 (rdU16At wmem0 (outOff.toNat + 6)).toNat, hld_flg, ?_⟩
              sym =>
                fsteps_nogrp
                · ftactic => exact hFail wmem0 m hw0Len hm0'
                · ftactic =>
                    have hVer : rdU16At wmem0 (outOff.toNat + 4) = 1#32 := by
                      rwa [rdU16At_ofNat16_setWidth] at hc
                    have hr8 : (outOff + 8).toNat = outOff.toNat + 8 :=
                      bv64_add_off outOff 8 (by omega)
                    c0_hcall hRd32
                    refine ⟨wmem0, SearchPrepMem hp h ext vs ⋆ Rtail,
                      by rw [hr8]; exact hout_fit 8 (by decide), hw0_lt64,
                      by unfold SearchPrepMem FullHdr.At; exact sep_cast hm0' (by ac_rfl), ?_⟩
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        have hr12 : (outOff + 12).toNat = outOff.toNat + 12 :=
                          bv64_add_off outOff 12 (by omega)
                        c0_hcall hRd32
                        refine ⟨wmem0, SearchPrepMem hp h ext vs ⋆ Rtail,
                          by rw [hr12]; exact hout_fit 12 (by decide), hw0_lt64,
                          by unfold SearchPrepMem FullHdr.At; exact sep_cast hm0' (by ac_rfl), ?_⟩
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            have hr16 : (outOff + 16).toNat = outOff.toNat + 16 :=
                              bv64_add_off outOff 16 (by omega)
                            c0_hcall hRd32
                            refine ⟨wmem0, SearchPrepMem hp h ext vs ⋆ Rtail,
                              by rw [hr16]; exact hout_fit 16 (by decide), hw0_lt64,
                              by unfold SearchPrepMem FullHdr.At; exact sep_cast hm0' (by ac_rfl),
                              ?_⟩
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                have hr20 : (outOff + 20).toNat = outOff.toNat + 20 :=
                                  bv64_add_off outOff 20 (by omega)
                                c0_hcall hRd32
                                refine ⟨wmem0, SearchPrepMem hp h ext vs ⋆ Rtail,
                                  by rw [hr20]; exact hout_fit 20 (by decide), hw0_lt64,
                                  by unfold SearchPrepMem FullHdr.At
                                     exact sep_cast hm0' (by ac_rfl), ?_⟩
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    have hr24 : (outOff + 24).toNat = outOff.toNat + 24 :=
                                      bv64_add_off outOff 24 (by omega)
                                    c0_hcall hRd32
                                    refine ⟨wmem0, SearchPrepMem hp h ext vs ⋆ Rtail,
                                      by rw [hr24]; exact hout_fit 24 (by decide), hw0_lt64,
                                      by unfold SearchPrepMem FullHdr.At
                                         exact sep_cast hm0' (by ac_rfl), ?_⟩
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic => exact hFail wmem0 m hw0Len hm0'
                                      · ftactic =>
                                          have hr24_m :
                                              (outOff.toNat + (24 : BitVec 64).toNat) % 2 ^ 64 =
                                                outOff.toNat + 24 := by
                                            rw [show ((24 : BitVec 64)).toNat = 24 from rfl,
                                              Nat.mod_eq_of_lt (by omega)]
                                          have hTotB : (rdU32At wmem0
                                              (outOff.toNat + 24)).toNat = outLen.toNat := by
                                            rw [hr24_m] at hc
                                            exact congrArg BitVec.toNat hc
                                          let nb := (rdU32At wmem0 (outOff.toNat + 8)).toNat
                                          let nc := (rdU32At wmem0 (outOff.toNat + 12)).toNat
                                          let nbev := (rdU32At wmem0 (outOff.toNat + 16)).toNat
                                          let ns := (rdU32At wmem0 (outOff.toNat + 20)).toNat
                                          have hz32 {off val : Nat}
                                              (hv : (rdU32At wmem0
                                                (outOff.toNat + off)).toNat = val) :
                                              (rdU32At wmem0 (outOff.toNat + off)).setWidth 64 =
                                                BitVec.ofNat 64 val := by
                                            apply BitVec.eq_of_toNat_eq; simp [hv]
                                          rw [hr8, hr12, hr16, hr20,
                                            hz32 (rfl : _ = nb), hz32 (rfl : _ = nc),
                                            hz32 (rfl : _ = nbev), hz32 (rfl : _ = ns)]
                                          refine wp_join_group (fun _ m_ => m = m_) ?_
                                            fun Js hJs => ?_
                                          · rintro _ _ m_ hmEq; subst hmEq
                                            exact vg_verify_main_body_wp hRd8 hExp hBase hCev
                                              hBev hDeriv hx hw0Len (Nat.le_refl _) hBytes32
                                              hBytes32 hOutOff32 houtLen32 houtIn hMagic hVer
                                              rfl rfl rfl rfl hTotB hm0' hFail hPostBytes
                                          · sym =>
                                              fsteps_nogrp
                                              · ftactic => exact hFail wmem0 m hw0Len hm0'
                                              · ftactic =>
                                                  refine hPostBytes 1#32 0#64 0#32 m
                                                    (Or.inr (Or.inl rfl))
                                                    (fun h0 => absurd h0 (by decide)) fun _ =>
                                                    ⟨wmem0, hw0Len, hm0',
                                                      fun h2 => absurd h2 (by decide),
                                                      Or.inl (by decide)⟩
                                              · ftactic => rfl
                                              · ftactic => rfl
                                              · ftactic => rfl
                                              · ftactic => rfl

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
