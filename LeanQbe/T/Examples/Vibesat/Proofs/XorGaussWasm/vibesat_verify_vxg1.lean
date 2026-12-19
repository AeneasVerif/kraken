/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.DerivLoops
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.DerivSrcs
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.VerifyLoops
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude

/-!
# WP Proof of `vibesat_verify_vxg1` (`Vibesat.Proofs.XorGaussWasm.vibesat_verify_vxg1`)

Proves `vibesat_verify_vxg1_wp` against `vibesatVerifyVxg1Spec` for
`Src.XorGaussWasm.Part2.vibesat_verify_vxg1_body` using `VerifyLoops.vg_verify_main_body_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
  LeanQbe.T.Examples.Kissat.Spec.Search LeanQbe.T.Examples.Vibesat.Ref
  LeanQbe.T.Examples.Vibesat.Spec LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
  LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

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
  change BitVec 64 at hp memBase memBytes outOff
  change BitVec 32 at outLen
  rcases hPre with ⟨F0, F_cur, h, ext, vs, memCap, R, hx, hBytesCap, hBytes32,
    hOutOff32, hm, hPost⟩
  dsimp only [Func.wp, Part2.vibesat_verify_vxg1_body]
  have hsplit : region memBase memCap.toNat =
      region memBase memBytes.toNat ⋆
        region (memBase + BitVec.ofNat 64 memBytes.toNat)
          (memCap.toNat - memBytes.toNat) := by
    have hs := region_split (a := memBase) (n1 := memBytes.toNat)
      (n2 := memCap.toNat - memBytes.toNat)
      (by rw [Nat.add_sub_of_le hBytesCap]; exact Nat.le_of_lt memCap.isLt)
    rwa [Nat.add_sub_of_le hBytesCap] at hs
  let Rtail :=
    region (memBase + BitVec.ofNat 64 memBytes.toNat) (memCap.toNat - memBytes.toNat) ⋆ R
  have hmSplit : (region memBase memBytes.toNat ⋆ (SearchPrepMem hp h ext vs ⋆ Rtail)) m := by
    rw [hsplit] at hm; dsimp only [Rtail]; fperm hm
  obtain ⟨wmem0, hw0Len, hm0⟩ := region_sep_elim hmSplit
  change (bytes memBase wmem0 ⋆ (SearchPrepMem hp h ext vs ⋆ Rtail)) m at hm0
  have hm0' : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem0 ⋆ Rtail) m := by
    dsimp only [wasmMemBytes]; fperm hm0
  have hw0_lt64 : wmem0.length < 2 ^ 64 := hw0Len ▸ memBytes.isLt
  have hFail : ∀ wmem' m', wmem'.length = memBytes.toNat →
      (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ Rtail) m' →
      Q (0#32, 0#64, 0#32, ()) m' := by
    intro wmem' m' hw' hm'
    refine hPost 0#32 0#64 0#32 m' (Or.inl rfl) (fun _ => ?_) (fun hne => absurd rfl hne)
    have hm1 : (wasmMemBytes memBase wmem' ⋆ (SearchPrepMem hp h ext vs ⋆ Rtail)) m' := by
      fperm hm'
    have hm2 := bytes_to_region hw' hm1
    rw [hsplit]; dsimp only [Rtail] at hm2; fperm hm2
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
      rw [hsplit]; dsimp only [Rtail] at hm0_r; fperm hm0_r
    · intro hrne
      rcases hnz hrne with ⟨wmemB, hwBLen, hmB, hUnsat, hCmt⟩
      dsimp only [Rtail, wasmMemBytes] at hmB
      have hmTail :
          (region (memBase + BitVec.ofNat 64 memBytes.toNat)
              (memCap.toNat - memBytes.toNat) ⋆
            (bytes memBase wmemB ⋆ SearchPrepMem hp h ext vs ⋆ R)) m' := by fperm hmB
      obtain ⟨wmemT, hwTLen, hmT⟩ := region_sep_elim hmTail
      change (bytes (memBase + BitVec.ofNat 64 memBytes.toNat) wmemT ⋆
        (bytes memBase wmemB ⋆ SearchPrepMem hp h ext vs ⋆ R)) m' at hmT
      have hmBT : ((bytes memBase wmemB ⋆
            bytes (memBase + BitVec.ofNat 64 wmemB.length) wmemT) ⋆
          (SearchPrepMem hp h ext vs ⋆ R)) m' := by
        rw [hwBLen]; fperm hmT
      have hlenFull : (wmemB ++ wmemT).length = memCap.toNat := by
        rw [List.length_append, hwBLen, hwTLen]; exact Nat.add_sub_of_le hBytesCap
      have hmFull :
          (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase (wmemB ++ wmemT) ⋆ R) m' := by
        have hmApp := sep_mono (P' := bytes memBase (wmemB ++ wmemT))
          (fun _ hb => bytes_append_elim
            (by rw [hwBLen, hwTLen, Nat.add_sub_of_le hBytesCap]; exact Nat.le_of_lt memCap.isLt)
            hb) hmBT
        dsimp only [wasmMemBytes]; fperm hmApp
      refine ⟨wmemB ++ wmemT, hlenFull, hmFull, hUnsat, ?_⟩
      rcases hCmt with hz | ⟨off, rfl, hTab⟩
      · exact Or.inl hz
      · exact Or.inr ⟨off, rfl, commitStepTableOk_append hlenFull (hwBLen ▸ hBytesCap)
          (hwBLen ▸ hTab)⟩
  clear hPost hm hmSplit hm0
  sym =>
    fsteps_nogrp
    · ftactic => exact hFail wmem0 m hw0Len hm0'
    · ftactic => exact hFail wmem0 m hw0Len hm0'
    · ftactic =>
        have houtLen32 : 32 ≤ outLen.toNat := Nat.le_of_not_lt ‹_›
        have houtIn : outOff.toNat + outLen.toNat ≤ memBytes.toNat := ‹_›
        have hout_fit : ∀ k, k + 4 ≤ 32 → outOff.toNat + k + 4 ≤ wmem0.length := fun k hk =>
          hw0Len ▸ Nat.le_trans (Nat.add_assoc _ _ _ ▸
            Nat.add_le_add_left (Nat.le_trans hk houtLen32) _) houtIn
        refine prep_vg_rd32 hRd32 (by simpa using hout_fit 0 (by decide)) hw0_lt64 hm0' ?_
        sym =>
          fsteps_nogrp
          · ftactic => exact hFail wmem0 m hw0Len hm0'
          · ftactic => exact hFail wmem0 m hw0Len hm0'
          · ftactic =>
              have hMagic : rdU32At wmem0 outOff.toNat = vxgMagic := ‹_›
              have hVer : rdU16At wmem0 (outOff.toNat + 4) = 1#32 := by
                have hc_raw : (BitVec.ofInt 16 (Int.ofBytes
                    (List.take 2 (List.drop (outOff.toNat + 4) wmem0)))).setWidth 32 = 1#32 := by
                  dsimp +zetaDelta only at *; simpa using ‹BitVec.setWidth 32 _ = 1›
                rwa [int_ofBytes_take2_drop_eq_rdU16At
                    (Nat.le_trans (Nat.add_le_add_left (by decide) _) (hout_fit 4 (by decide))),
                  rdU16At_ofNat16_setWidth] at hc_raw
              have hrk (k : Nat) (hk : k < 32) : outOff.toNat + k < 2 ^ 64 :=
                Nat.lt_trans (Nat.add_lt_add hOutOff32 hk) (by decide)
              have hr8 : (outOff + 8).toNat = outOff.toNat + 8 :=
                bv64_add_nat_k _ 8 (hrk 8 (by decide))
              have hr12 : (outOff + 12).toNat = outOff.toNat + 12 :=
                bv64_add_nat_k _ 12 (hrk 12 (by decide))
              have hr16 : (outOff + 16).toNat = outOff.toNat + 16 :=
                bv64_add_nat_k _ 16 (hrk 16 (by decide))
              have hr20 : (outOff + 20).toNat = outOff.toNat + 20 :=
                bv64_add_nat_k _ 20 (hrk 20 (by decide))
              have hr24 : (outOff + 24).toNat = outOff.toNat + 24 :=
                bv64_add_nat_k _ 24 (hrk 24 (by decide))
              refine prep_vg_rd32 hRd32
                (by rw [hr8]; exact hout_fit 8 (by decide)) hw0_lt64 hm0' ?_
              sym => fsteps_nogrp; ftactic =>
                refine prep_vg_rd32 hRd32
                  (by rw [hr12]; exact hout_fit 12 (by decide)) hw0_lt64 hm0' ?_
                sym => fsteps_nogrp; ftactic =>
                  refine prep_vg_rd32 hRd32
                    (by rw [hr16]; exact hout_fit 16 (by decide)) hw0_lt64 hm0' ?_
                  sym => fsteps_nogrp; ftactic =>
                    refine prep_vg_rd32 hRd32
                      (by rw [hr20]; exact hout_fit 20 (by decide)) hw0_lt64 hm0' ?_
                    sym => fsteps_nogrp; ftactic =>
                      refine prep_vg_rd32 hRd32
                        (by rw [hr24]; exact hout_fit 24 (by decide)) hw0_lt64 hm0' ?_
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact hFail wmem0 m hw0Len hm0'
                        · ftactic =>
                            have hc : rdU32At wmem0 (outOff + 24).toNat = outLen := ‹_›
                            rw [hr24] at hc
                            have hTotB :
                                (rdU32At wmem0 (outOff.toNat + 24)).toNat = outLen.toNat :=
                              congrArg BitVec.toNat hc
                            let nb := (rdU32At wmem0 (outOff.toNat + 8)).toNat
                            let nc := (rdU32At wmem0 (outOff.toNat + 12)).toNat
                            let nbev := (rdU32At wmem0 (outOff.toNat + 16)).toNat
                            let ns := (rdU32At wmem0 (outOff.toNat + 20)).toNat
                            have hz32 {off val : Nat}
                                (hv : (rdU32At wmem0 (outOff.toNat + off)).toNat = val) :
                                (rdU32At wmem0 (outOff.toNat + off)).setWidth 64 =
                                  BitVec.ofNat 64 val := by
                              apply BitVec.eq_of_toNat_eq; simp [hv]
                            rw [hr8, hr12, hr16, hr20,
                              hz32 (rfl : _ = nb), hz32 (rfl : _ = nc),
                              hz32 (rfl : _ = nbev), hz32 (rfl : _ = ns)]
                            refine wp_join_group (fun (_ : Tup Val []) m_ => m = m_) ?_
                              fun Js hJs => ?_
                            · rintro _ _ m_ hmEq; rw [← hmEq]
                              peel_blocks
                              exact vg_verify_main_body_wp hRd8 hExp hBase hCev
                                hBev hDeriv hx hw0Len (Nat.le_refl _) hBytes32
                                hBytes32 hOutOff32 houtLen32 houtIn hMagic hVer
                                rfl rfl rfl rfl hTotB hm0' hFail hPostBytes
                            · sym =>
                                fsteps_nogrp
                                · ftactic => exact hFail wmem0 m hw0Len hm0'
                                · ftactic =>
                                    exact hPostBytes 1#32 0#64 0#32 m (Or.inr (Or.inl rfl))
                                      (fun h0 => absurd h0 (by decide)) fun _ =>
                                      ⟨wmem0, hw0Len, hm0', fun h2 => absurd h2 (by decide),
                                        Or.inl (by decide)⟩
                                · ftactic => rfl
                                · ftactic => rfl
                                · ftactic => rfl
                                · ftactic => rfl

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
