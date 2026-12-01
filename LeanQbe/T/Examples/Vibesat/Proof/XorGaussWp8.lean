/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proof.XorF2
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp0
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp1
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp2
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp3
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp4
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp5
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp6
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp7
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts4
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep

/-!
# Canonical WP Proofs for `vibesat_commit_vxg1` and `xorGaussCert` (`XorGaussWp8`)

Completes the Phase-4 commit verifier (`vibesat_commit_vxg1`), the top-level
`vibesat_xorgauss_wasm_fuel` / `vibesat_xorgauss_wasm` wrappers bridging `WasmVmFrame`
and `WasmPost`, and packages the full `18`-function segment certificate `xorGaussCert`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp8

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Spec.FullArenaTactics
open LeanQbe.T.Examples.Kissat.Proof.Spec.FullBvaFwdHelpers
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Src
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp0
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp1
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp2
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp3
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp4
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp5
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp6

open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp7

public theorem vibesat_commit_vxg1_wp (Γ : Env) (hDeps : Γ.Sat xorGaussDeps)
    (hSat : Γ.Sat xorGaussSpecs)
    (a : Tup Val [i64, i64, i64, i32, i32]) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hPre : vibesatCommitVxg1Spec a m Q X) :
    Func.wp Γ XorGaussWasm.Part2.vibesat_commit_vxg1_body a m Q X := by
  rcases a with ⟨h, memBase, stepOffAddr, nSteps, provenUnsat, ⟨⟩⟩
  obtain ⟨c, F0, F_cur, ext, s, wmem, memCap, R, rfl, hInv, hLev, hCap, hUnsat, hTblCases,
    hm, hk⟩ := hPre
  unfold Func.wp XorGaussWasm.Part2.vibesat_commit_vxg1_body; simp only
  c0_hfast
  · have hFcurU := hUnsat hc
    have hF0U := hInv.sparseW.2.1.ext_sound.2 hFcurU
    have hm0 : (FullMem c s ⋆
        (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ wasmMemBytes memBase wmem ⋆ R)) m := by
      unfold FullM6HdrMem at hm; exact sep_cast hm (by ac_rfl)
    have hst := store_full_inconsistent 1#64 hm0
    c0_hfast
    exact hk 20#64 ext { s with core := { s.core with inconsistent := 1#64 } } _
      (fullM6HdrInvW_set_inconsistent hInv hFcurU) (by simp) hLev (Nat.le_refl _)
      (fun _ => hF0U) (by simp) (by unfold FullM6HdrMem; exact sep_cast ‹_› (by ac_rfl))
  · exact hk 1#64 ext s m hInv.toInv (by simp) hLev (Nat.le_refl _) (by simp) (by simp) hm
  · have hm0 : (FullMem c s ⋆
        (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ wasmMemBytes memBase wmem ⋆ R)) m := by
      unfold FullM6HdrMem at hm; exact sep_cast hm (by ac_rfl)
    have hTmp := load_full_tmp_lits_ptr hm0
    dsimp only; c0_hfast
    have hp0 : provenUnsat = 0#32 := by assumption
    have hnPos : nSteps.toNat ≠ 0 := fun hz => hc (BitVec.eq_of_toNat_eq (by simpa using hz))
    rcases hTblCases hp0 with h0 | ⟨off, hOff, hTbl⟩
    · exact absurd h0 hnPos
    · have ⟨hwlen, hStepBnd, hSteps⟩ := hTbl
      refine wp_while_state (fun st : FullState × Nat => (BitVec.ofNat 32 st.2, ()))
        (fun st => nSteps.toNat - st.2)
        (fun st mCur =>
          FullM6HdrInvW c F0 F_cur ext st.1 ∧
          st.1.core.cur_level = 0 ∧
          st.1.core.cur_vars = s.core.cur_vars ∧
          st.1.core.fuel.toNat ≤ s.core.fuel.toNat ∧
          st.2 ≤ nSteps.toNat ∧
          (FullM6HdrMem c ext st.1 ⋆ wasmMemBytes memBase wmem ⋆ R) mCur) ?_ ?_
      · intro J hJ
        c0_hfast
        exact hJ (s, 0) m ⟨hInv, hLev, rfl, Nat.le_refl _, Nat.zero_le _, hm⟩
      · rintro J ⟨sCur, idx⟩ mCur ⟨hInvCur, hLevCur, hVarsCur, hFuelCur, hIdxLe, hmCur⟩ hRec
        c0_hfast_nogrp
        · have hN32 : nSteps.toNat < 2 ^ 32 := nSteps.isLt
          have hIdx32 : idx < 2 ^ 32 := by omega
          have hIdxLt : idx < nSteps.toNat := by
            simpa [Nat.mod_eq_of_lt hIdx32] using ‹idx % 2 ^ 32 < nSteps.toNat›
          dsimp only at *
          have hStep := hSteps idx hIdxLt
          dsimp only [derivStepOutK, derivStepRhs, derivStepOutVars] at hStep
          obtain ⟨hOutK, hRhs, hScBnd, hPw, hVars, hXs⟩ := hStep
          have hAddr0 : stepOffAddr + BitVec.setWidth 64 (BitVec.ofNat 32 idx) * 4 =
              memBase + BitVec.ofNat 64 (off + 4 * idx) := by
            rw [hOff, BitVec.add_assoc, BitVec.ofNat_add]
            congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.mul_comm]
          rw [wp_load]; refine ⟨rdU32At wmem (off + 4 * idx),
            load_wmem_u32_at hInvCur (by omega) (by omega) hAddr0 hmCur, ?_⟩
          c0_hfast_nogrp
          let sc := (rdU32At wmem (off + 4 * idx)).toNat
          have hSc64 : BitVec.setWidth 64 (rdU32At wmem (off + 4 * idx)) = BitVec.ofNat 64 sc := by
            apply BitVec.eq_of_toNat_eq; simp [sc]
          have hSc4 : memBase + BitVec.setWidth 64 (rdU32At wmem (off + 4 * idx)) + 4 =
              memBase + BitVec.ofNat 64 (sc + 4) := by
            rw [hSc64, BitVec.add_assoc, BitVec.ofNat_add]; rfl
          rw [wp_load]; refine ⟨BitVec.truncate 16 (rdU16At wmem (sc + 4)),
            load_wmem_u16_at (by omega) (by omega) hSc4 hmCur, ?_⟩
          c0_hfast_nogrp
          have hSc6 : memBase + BitVec.setWidth 64 (rdU32At wmem (off + 4 * idx)) + 6 =
              memBase + BitVec.ofNat 64 (sc + 6) := by
            rw [hSc64, BitVec.add_assoc, BitVec.ofNat_add]; rfl
          rw [wp_load]; refine ⟨(rdU8 wmem (sc + 6)).toBitVec,
            load_wmem_u8_at (by omega) (by omega) hSc6 hmCur, ?_⟩
          c0_hfast_nogrp
          have hSc7 : memBase + BitVec.setWidth 64 (rdU32At wmem (off + 4 * idx)) + 7 =
              memBase + BitVec.ofNat 64 (sc + 7) := by
            rw [hSc64, BitVec.add_assoc, BitVec.ofNat_add]; rfl
          rw [wp_load]; refine ⟨(rdU8 wmem (sc + 7)).toBitVec,
            load_wmem_u8_at (by omega) (by omega) hSc7 hmCur, ?_⟩
          c0_hfast_nogrp
          have hSc8 : memBase + BitVec.setWidth 64 (rdU32At wmem (off + 4 * idx)) + 8 =
              memBase + BitVec.ofNat 64 (sc + 8) := by
            rw [hSc64, BitVec.add_assoc, BitVec.ofNat_add]; rfl
          rw [wp_load]; refine ⟨(rdU8 wmem (sc + 8)).toBitVec,
            load_wmem_u8_at (by omega) (by omega) hSc8 hmCur, ?_⟩
          c0_hfast_nogrp
          refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mJ =>
              ∃ sJ, FullM6HdrInvW c F0 F_cur ext sJ ∧ sJ.core.cur_level = 0 ∧
                sJ.core.cur_vars = s.core.cur_vars ∧ sJ.core.fuel.toNat ≤ s.core.fuel.toNat ∧
                (FullM6HdrMem c ext sJ ⋆ wasmMemBytes memBase wmem ⋆ R) mJ) ?_ ?_
          · intro _ _ mJ ⟨sJ, hInvJ, hLevJ, hVarsJ, hFuelJ, hmJ⟩
            c0_hfast
            have hIdx1 : BitVec.ofNat 32 idx + 1 = BitVec.ofNat 32 (idx + 1) := by
              apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 32)]
            rw [hIdx1]
            exact hRec (sJ, idx + 1) mJ (by omega)
              ⟨hInvJ, hLevJ, hVarsJ, hFuelJ, by omega, hmJ⟩
          · intro _Js hJs
            c0_hfast_nogrp
            ·   c0_hfast_nogrp
                let nSrcs := (rdU16At wmem (sc + 4)).toNat
                let outK := (rdU8 wmem (sc + 6)).toNat
                let rhsBV : BitVec 8 := (rdU8 wmem (sc + 7)).toBitVec
                let ovOff := sc + 12 + 4 * nSrcs
                let ovAddr := memBase + BitVec.ofNat 64 ovOff
                have hScBndL : sc + 12 + 4 * (nSrcs + outK) ≤ memCap := hScBnd
                have hPwL : List.Pairwise (· < ·)
                    (List.map (fun t => (rdU32At wmem (ovOff + 4 * t)).toNat)
                      (List.range outK)) := hPw
                have hVarsL : ∀ v ∈ List.map (fun t => (rdU32At wmem (ovOff + 4 * t)).toNat)
                    (List.range outK), v < s.core.cur_vars := hVars
                have hXsL : XorVarsSound (cnfOfClauses F_cur)
                    (List.map (fun t => (rdU32At wmem (ovOff + 4 * t)).toNat) (List.range outK))
                    ((BitVec.ofNat 8 (rdU8 wmem (sc + 7)).toNat) == 1#8) := hXs
                have hRhsEq : BitVec.ofNat 8 (rdU8 wmem (sc + 7)).toNat = rhsBV := by
                  apply BitVec.eq_of_toNat_eq; simp [rhsBV]
                have hRhsBnd : rhsBV.toNat ≤ 1 := by rw [← hRhsEq]; exact hRhs
                have hRhsBool : (BitVec.ofNat 8 (rdU8 wmem (sc + 7)).toNat == 1#8) =
                    (rhsBV == 1#8) := by rw [hRhsEq]
                have hOvAddrEq : memBase + BitVec.setWidth 64 (rdU32At wmem (off + 4 * idx)) + 12 +
                    BitVec.setWidth 64 (BitVec.setWidth 32
                      (BitVec.truncate 16 (rdU16At wmem (sc + 4)))) * 4 = ovAddr := by
                  dsimp only [ovAddr, ovOff]
                  rw [hSc64, BitVec.add_assoc memBase, BitVec.add_assoc memBase]
                  congr 1; apply BitVec.eq_of_toNat_eq
                  have h16 : (BitVec.setWidth 32
                      (BitVec.truncate 16 (rdU16At wmem (sc + 4)))).toNat =
                      nSrcs := trunc16_rdU16At_toNat wmem (sc + 4)
                  have h16_64 : (BitVec.setWidth 64 (BitVec.setWidth 32
                      (BitVec.truncate 16 (rdU16At wmem (sc + 4))))).toNat = nSrcs := by
                    rw [BitVec.toNat_setWidth, h16]; exact Nat.mod_eq_of_lt (by omega)
                  have h12 : (12 : BitVec 64).toNat = 12 := rfl
                  have h4 : (4 : BitVec 64).toNat = 4 := rfl
                  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
                    h16_64, h12, h4]
                  rw [Nat.mod_eq_of_lt (by omega : sc < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : sc + 12 < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : nSrcs * 4 < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : sc + 12 + nSrcs * 4 < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : sc + 12 + 4 * nSrcs < 2 ^ 64)]
                  omega
                refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mJ =>
                    ∃ sJ, FullM6HdrInvW c F0 F_cur ext sJ ∧ sJ.core.cur_level = 0 ∧
                      sJ.core.cur_vars = s.core.cur_vars ∧ sJ.core.fuel.toNat ≤ s.core.fuel.toNat ∧
                      (FullM6HdrMem c ext sJ ⋆ wasmMemBytes memBase wmem ⋆ R) mJ) ?_ ?_
                · intro _ _ mJ hJ; c0_hfast; exact hJs () mJ hJ
                · intro _Js1 hJs1
                  c0_hfast_nogrp
                  · have hK1 : outK = 1 := by
                      have hc1 : BitVec.setWidth 32 (rdU8 wmem (sc + 6)).toBitVec = 1 := by
                        assumption
                      have := congrArg BitVec.toNat hc1; simp at this; exact this
                    have hOv1 : ovOff + 4 ≤ wmem.length := by
                      dsimp only [ovOff]; have := hScBndL; rw [hK1] at this; omega
                    have hV0lt : (rdU32At wmem ovOff).toNat < sCur.core.cur_vars := by
                      rw [hVarsCur]; exact hVarsL _ (by simp [hK1, List.range_one])
                    have hXs1 : XorVarsSound (cnfOfClauses F_cur) [(rdU32At wmem ovOff).toNat]
                        (rhsBV == 1#8) := by
                      rw [← hRhsBool]
                      simpa [hK1, List.range_one] using hXsL
                    have hHasU := Kissat.Proof.Clause.Spec.has_kissat_assign_unit
                      (deps_sat_clause hDeps)
                    rw [hOvAddrEq]
                    exact vg_commit_case_unit_wp hHasU hInvCur hLevCur (by omega) hOv1 rfl
                      hRhsBnd hV0lt hXs1 hmCur
                      (fun s' m' h1 h2 h3 h4 h5 => hJs1 () m' ⟨s', h1, h2, by omega, by omega, h5⟩)
                      (fun ext' s' m' h1 h2 h3 h4 h5 => hk 20#64 ext' s' m' h1 (by simp) h2
                        (by omega) (fun _ => h4) (by simp) h5)
                  · refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mJ =>
                        ∃ sJ, FullM6HdrInvW c F0 F_cur ext sJ ∧ sJ.core.cur_level = 0 ∧
                          sJ.core.cur_vars = s.core.cur_vars ∧
                          sJ.core.fuel.toNat ≤ s.core.fuel.toNat ∧
                          (FullM6HdrMem c ext sJ ⋆ wasmMemBytes memBase wmem ⋆ R) mJ) ?_ ?_
                    · intro _ _ mJ hJ; c0_hfast; exact hJs1 () mJ hJ
                    · intro _Js2 hJs2
                      c0_hfast_nogrp
                      · have hK2 : outK = 2 := by
                          have hc2 : BitVec.setWidth 32 (rdU8 wmem (sc + 6)).toBitVec = 2 := by
                            assumption
                          have := congrArg BitVec.toNat hc2; simp at this; exact this
                        have hOv2 : ovOff + 8 ≤ wmem.length := by
                          dsimp only [ovOff]; have := hScBndL; rw [hK2] at this; omega
                        have hR2 : List.range 2 = [0, 1] := by decide
                        have hV0lt : (rdU32At wmem ovOff).toNat < sCur.core.cur_vars := by
                          rw [hVarsCur]; exact hVarsL _ (by simp [hK2, hR2])
                        have hV1lt : (rdU32At wmem (ovOff + 4)).toNat < sCur.core.cur_vars := by
                          rw [hVarsCur]; exact hVarsL _ (by simp [hK2, hR2])
                        have hXs2 : XorVarsSound (cnfOfClauses F_cur)
                            [(rdU32At wmem ovOff).toNat, (rdU32At wmem (ovOff + 4)).toNat]
                            (rhsBV == 1#8) := by
                          rw [← hRhsBool]
                          simpa [hK2, hR2] using hXsL
                        have hHasB := hDeps.has
                          (e := Kissat.Proof.Watch.Spec.e_kissat_has_binary)
                          (by simp [xorGaussDeps, Kissat.Proof.Watch.Spec.mem_kissat_has_binary])
                          Kissat.Proof.Watch.Spec.fullHasBinSpec_xfree
                        have hAddB := Kissat.Proof.Clause.Spec.has_kissat_new_binary_clause
                          (deps_sat_clause hDeps)
                        rw [hOvAddrEq]
                        exact vg_commit_case_bin_wp hHasB hAddB hInvCur hLevCur (by omega) hOv2
                          rfl hRhsBnd hV0lt hV1lt hXs2 hmCur
                          (fun s' m' h1 h2 h3 h4 h5 =>
                            hJs2 () m' ⟨s', h1, h2, by omega, by omega, h5⟩)
                          (fun r s' m' h1 hr h2 h3 h4 h5 => hk r ext s' m' h1
                            (by rcases hr with rfl | rfl <;> simp) h2 (by omega)
                            (fun hr20 => h4 hr20)
                            (fun h10 => by rcases hr with rfl | rfl <;> cases h10)
                            h5)
                      · refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mJ =>
                            ∃ sJ, FullM6HdrInvW c F0 F_cur ext sJ ∧ sJ.core.cur_level = 0 ∧
                              sJ.core.cur_vars = s.core.cur_vars ∧
                              sJ.core.fuel.toNat ≤ s.core.fuel.toNat ∧
                              (FullM6HdrMem c ext sJ ⋆ wasmMemBytes memBase wmem ⋆ R) mJ) ?_ ?_
                        · intro _ _ mJ hJ; c0_hfast; exact hJs2 () mJ hJ
                        · intro _Js3 hJs3
                          refine wp_join_state (ts := []) (fun _ : Unit => ()) (fun _ mC =>
                              mC = mCur ∧ (outK = 3 ∨ outK = 4)) ?_ ?_
                          · intro _ _ mC ⟨rfl, hK34⟩
                            dsimp only at *
                            c0_hfast_nogrp
                            let outK32 : BitVec 32 :=
                              BitVec.setWidth 32 (rdU8 wmem (sc + 6)).toBitVec
                            let ovs := List.map (fun t => (rdU32At wmem (ovOff + 4 * t)).toNat)
                              (List.range outK)
                            have hOutK32 : outK32 = BitVec.ofNat 32 outK := by
                              apply BitVec.eq_of_toNat_eq; simp [outK32, outK]
                            have hOvsLen : ovs.length = outK := by simp [ovs]
                            have hOvsGet : ∀ j < outK,
                                ovs[j]?.getD 0 = (rdU32At wmem (ovOff + 4 * j)).toNat := by
                              intro j hj; simp [ovs, hj]
                            have hOv34 : ovOff + 4 * outK ≤ wmem.length := by
                              dsimp only [ovOff]; have := hScBndL; omega
                            have hPw' : ovs.Pairwise (· < ·) := hPwL
                            have hVars' : ∀ v ∈ ovs, v < sCur.core.cur_vars := by
                              intro v hv; rw [hVarsCur]; exact hVarsL v hv
                            have hXs' : XorVarsSound (cnfOfClauses F_cur) ovs (rhsBV == 1#8) := by
                              rw [← hRhsBool]; exact hXsL
                            have hHasT := hDeps.has
                              (e := Kissat.Proof.Watch.Spec.e_kissat_has_ternary)
                              (by simp [xorGaussDeps,
                                Kissat.Proof.Watch.Spec.mem_kissat_has_ternary])
                              Kissat.Proof.Watch.Spec.fullHasTernarySpec_xfree
                            have hAddC := Kissat.Proof.Clause.Spec.has_kissat_new_clause
                              (deps_sat_clause hDeps)
                            have hPop := hSat.has
                              (e := ⟨"vg_popcnt32", [i32], [i32], vgPopcnt32Spec, true⟩)
                              (by simp [xorGaussSpecs]) (by xfree)
                            rw [hOvAddrEq]
                            exact vg_commit_case_clause_loop_wp hHasT hAddC hPop hInvCur hLevCur
                              (by omega) hOv34 rfl hK34 hRhsBnd hOutK32 rfl rfl hOvsLen
                              hOvsGet hPw' hVars' hXs' hmCur
                              (fun s' m' h1 h2 h3 h4 h5 =>
                                hJs3 () m' ⟨s', h1, h2, by omega, by omega, h5⟩)
                              (fun ext' s' m' h1 h2 h3 h4 => hk 1#64 ext' s' m' h1 (by simp) h2
                                (by omega) (by simp) (by simp) h4)
                          · intro _JsC hJsC
                            c0_hfast
                            · have hK3 : outK = 3 := by
                                have hc3 :
                                    BitVec.setWidth 32 (rdU8 wmem (sc + 6)).toBitVec = 3 := by
                                  assumption
                                have := congrArg BitVec.toNat hc3; simp at this; exact this
                              exact hJsC () mCur ⟨rfl, Or.inl hK3⟩
                            · have hK4 : outK = 4 := by
                                have hc4 :
                                    BitVec.setWidth 32 (rdU8 wmem (sc + 6)).toBitVec = 4 := by
                                  assumption
                                have := congrArg BitVec.toNat hc4; simp at this; exact this
                              exact hJsC () mCur ⟨rfl, Or.inr hK4⟩
                            · exact hJs3 () mCur ⟨sCur, hInvCur, hLevCur, hVarsCur, hFuelCur, hmCur⟩
            · exact hJs () mCur ⟨sCur, hInvCur, hLevCur, hVarsCur, hFuelCur, hmCur⟩
            · exact hJs () mCur ⟨sCur, hInvCur, hLevCur, hVarsCur, hFuelCur, hmCur⟩
        · exact vg_commit_tail_wp hDeps hInvCur hLevCur hmCur fun r ext' s' m' hInv' hr hLev'
            hFuel' hU hExt hm' => hk r ext' s' m' hInv' hr hLev'
            (Nat.le_trans hFuel' hFuelCur) hU hExt hm'

/-! ## 3. Top-Level Wasm Fuel/Wrapper WP Proofs & Segment Certificate -/

public theorem vibesat_xorgauss_wasm_fuel_wp (Γ : Env) (hDeps : Γ.Sat xorGaussDeps)
    (hSat : Γ.Sat xorGaussSpecs)
    (a : Tup Val [i64, i64, i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hPre : vibesatXorgaussWasmFuelSpec a m Q X) :
    Func.wp Γ XorGaussWasm.Part2.vibesat_xorgauss_wasm_fuel_body a m Q X := by
  rcases a with ⟨h, vmCtx, fuel, ⟨⟩⟩
  obtain ⟨c, F0, ext, s, memBase, memLen, memCap, R, rfl, hvm, hfuel, hInv, hLev, hWmem, hk⟩ := hPre
  unfold WasmVmFrame WasmMemInv at hWmem hk
  simp only [ite_true] at hWmem hk
  rcases hWmem with ⟨hLenLeCap, hFrame⟩
  change (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
    cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
    (FullM6HdrMem c ext s ⋆ R)) m at hFrame
  unfold Func.wp XorGaussWasm.Part2.vibesat_xorgauss_wasm_fuel_body; simp only
  have hmHdr : (FullM6HdrMem c ext s ⋆ (cell64 vmCtx memBase ⋆
      cell64 (vmCtx + 8#64) memLen ⋆ cell64 (vmCtx + 16#64) memCap ⋆
      region memBase memCap.toNat ⋆ R)) m := sep_cast hFrame (by ac_rfl)
  have hm1 := fullM6HdrMem_to_fullMem hmHdr
  have hIncons := load_full_inconsistent hm1
  have hDense := load_full_dense_mode hm1
  have hCurLv := load_full_cur_level hm1
  have hUnass := load_full_unassigned hm1
  c0_hfast
  all_goals try
    exact hk 1#64 ext s memLen m hInv (Nat.le_refl _) (by simp) hLev (Nat.le_refl _)
      (by simp) (by simp) ⟨hLenLeCap, hFrame⟩
  have hFrameCells : (cell (t := i64) vmCtx memBase ⋆ cell (t := i64) (vmCtx + 8#64) memLen ⋆
      cell (t := i64) (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
      (FullM6HdrMem c ext s ⋆ R)) m := by
    unfold cell64 at hFrame; exact hFrame
  have hmBase : (cell (t := i64) vmCtx memBase ⋆ (cell (t := i64) (vmCtx + 8#64) memLen ⋆
      cell (t := i64) (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
      (FullM6HdrMem c ext s ⋆ R))) m := sep_cast hFrameCells (by ac_rfl)
  have hmLen : (cell (t := i64) (vmCtx + 8#64) memLen ⋆ (cell (t := i64) vmCtx memBase ⋆
      cell (t := i64) (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
      (FullM6HdrMem c ext s ⋆ R))) m := sep_cast hFrameCells (by ac_rfl)
  have hmCap : (cell (t := i64) (vmCtx + 16#64) memCap ⋆ (cell (t := i64) vmCtx memBase ⋆
      cell (t := i64) (vmCtx + 8#64) memLen ⋆ region memBase memCap.toNat ⋆
      (FullM6HdrMem c ext s ⋆ R))) m := sep_cast hFrameCells (by ac_rfl)
  have hVm0 : vmCtx + BitVec.ofNat 64 0 * 8 = vmCtx := by simp
  rw [wp_load]; refine ⟨memBase, ?_, ?_⟩
  · dsimp only; rw [hVm0]; exact loadVal_cell (by decide) hmBase
  c0_hfast_nogrp
  have hVm1 : vmCtx + BitVec.ofNat 64 1 * 8 = vmCtx + 8#64 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [wp_load]; refine ⟨memLen, ?_, ?_⟩
  · dsimp only; rw [hVm1]; exact loadVal_cell (by decide) hmLen
  c0_hfast_nogrp
  have hVm2 : vmCtx + BitVec.ofNat 64 2 * 8 = vmCtx + 16#64 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [wp_load]; refine ⟨memCap, ?_, ?_⟩
  · dsimp only; rw [hVm2]; exact loadVal_cell (by decide) hmCap
  c0_hfast_nogrp
  · exact hk 1#64 ext s memLen m hInv (Nat.le_refl _) (by simp) hLev
      (Nat.le_refl _) (by simp) (by simp) ⟨hLenLeCap, hFrame⟩
  · exact hk 1#64 ext s memLen m hInv (Nat.le_refl _) (by simp) hLev
      (Nat.le_refl _) (by simp) (by simp) ⟨hLenLeCap, hFrame⟩
  · exact absurd ‹_› (Nat.not_lt.mpr hLenLeCap)
  · have h524 : (524288 : BitVec 64).toNat = 524288 := rfl
    have h524' : (524288#64).toNat = 524288 := rfl
    have hFff : (4294967295#64).toNat = 4294967295 := rfl
    have hFff' : (4294967295 : BitVec 64).toNat = 4294967295 := rfl
    have hMemLo : 524288 ≤ memLen.toNat := by omega
    refine wp_join_state (ts := [i64]) (fun (mb : BitVec 64) => (mb, ())) (fun mb mJ =>
        m = mJ ∧ 524288 ≤ mb.toNat ∧ mb.toNat ≤ memLen.toNat ∧ mb.toNat ≤ 4294967295) ?_ ?_
    · intro _J mb mJ ⟨rfl, hMbLo, hMbLe, hMbHi⟩
      c0_hfast_nogrp
      · exact hk 1#64 ext s memLen m hInv (Nat.le_refl _) (by simp) hLev
          (Nat.le_refl _) (by simp) (by simp) ⟨hLenLeCap, hFrame⟩
      · have hAndLe : (mb &&& ~~~65535).toNat ≤ mb.toNat := by
          simp only [BitVec.toNat_and]; exact Nat.and_le_left
        have hBytesLo : 524288 ≤ (mb &&& ~~~65535).toNat := by omega
        have hExp := hSat.has
          (e := ⟨"vibesat_export_vin1", [i64, i64, i64], [Ty.bool, i32, i32],
            vibesatExportVin1Spec, true⟩) (by simp [xorGaussSpecs]) (by xfree)
        unfold wp; simp only [vals, Arg.val]
        refine ⟨_, X, hExp _ _ _ _ ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
        refine ⟨c, F0, ext, s, memCap,
          (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
            cell64 (vmCtx + 16#64) memCap ⋆ R),
          rfl, hInv, hBytesLo, (by omega), (by omega),
          (by unfold FullM6HdrMem at hFrame ⊢; exact sep_cast hFrame (by ac_rfl)), ?_⟩
        intro ok outOff outMax m1 hOkBnd hm1
        dsimp only; c0_hfast_nogrp
        · obtain ⟨hOffLo, hMaxLo, hOffMax⟩ := hOkBnd (by assumption)
          have hWasm := hDeps.has
            (e := ⟨"vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32],
              vibesatWasmExternSpec, true⟩)
            (by simp [xorGaussDeps]) (by xfree)
          unfold wp; simp only [vals, Arg.val]
          refine ⟨_, X, hWasm _ _ _ _ ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
          refine ⟨memBase, memLen, memCap, (fun hm => (FullM6HdrMem c ext s ⋆ R) hm), ?_, ?_⟩
          · refine ⟨hLenLeCap, ?_⟩
            change (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
              cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
              (FullM6HdrMem c ext s ⋆ R)) m1
            exact sep_cast hm1 (by ac_rfl)
          · rintro ⟨trap, cycles, outLen, ⟨⟩⟩ m2 ⟨hTrap, hCyc, memLen', hLenLe', hWmem2⟩
            unfold WasmMemInv at hWmem2; simp only [ite_true] at hWmem2
            rcases hWmem2 with ⟨hLenLeCap', hFrame2⟩
            change (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
              cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
              (FullM6HdrMem c ext s ⋆ R)) m2 at hFrame2
            dsimp only; c0_hfast_nogrp
            · exact hk 1#64 ext s memLen' m2 hInv hLenLe' (by simp) hLev
                (Nat.le_refl _) (by simp) (by simp) ⟨hLenLeCap', hFrame2⟩
            · exact hk 1#64 ext s memLen' m2 hInv hLenLe' (by simp) hLev
                (Nat.le_refl _) (by simp) (by simp) ⟨hLenLeCap', hFrame2⟩
            · exact hk 1#64 ext s memLen' m2 hInv hLenLe' (by simp) hLev
                (Nat.le_refl _) (by simp) (by simp) ⟨hLenLeCap', hFrame2⟩
            · obtain ⟨hLenS, F_cur, hWit⟩ := hInv.sparse.1
              have hInvW : FullM6HdrInvW c F0 F_cur ext s :=
                FullM6HdrInvW.mk_inv hInv.cfgOk hInv.extOk ⟨hLenS, hWit, hInv.sparse.2⟩
              have hVer := hSat.has
                (e := ⟨"vibesat_verify_vxg1", [i64, i64, i64, i64, i32], [i32, i64, i32],
                  vibesatVerifyVxg1Spec, true⟩) (by simp [xorGaussSpecs]) (by xfree)
              unfold wp; simp only [vals, Arg.val]
              refine ⟨_, X, hVer _ _ _ _ ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
              refine ⟨c, F0, F_cur, ext, s, memCap,
                (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
                  cell64 (vmCtx + 16#64) memCap ⋆ R),
                rfl, hInvW, hLev, (by omega), (by omega), outOff.isLt,
                (by unfold FullM6HdrMem at hFrame2 ⊢; exact sep_cast hFrame2 (by ac_rfl)), ?_⟩
              intro res stepOffAddr nSteps m3 hResCases hRes0 hResNe
              c0_hfast_nogrp
              · refine hk 1#64 ext s memLen' m3 hInv hLenLe' (by simp) hLev
                  (Nat.le_refl _) (by simp) (by simp) ⟨hLenLeCap', ?_⟩
                change (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
                  cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
                  (FullM6HdrMem c ext s ⋆ R)) m3
                exact sep_cast (hRes0 (by assumption)) (by ac_rfl)
              · have hNe0 : res ≠ 0#32 := by assumption
                obtain ⟨wmem, hwlen, hm3w, hUnsat2, hTbl⟩ := hResNe hNe0
                refine wp_join_state (ts := [i32]) (fun (pu : BitVec 32) => (pu, ())) (fun pu mJ =>
                    m3 = mJ ∧ pu = (if res == 2#32 then 1#32 else 0#32)) ?_ ?_
                · intro _J pu mJ ⟨rfl, hPuEq⟩
                  dsimp only
                  have hCom := hSat.has
                    (e := ⟨"vibesat_commit_vxg1", [i64, i64, i64, i32, i32], [i64],
                      vibesatCommitVxg1Spec, true⟩) (by simp [xorGaussSpecs]) (by xfree)
                  unfold wp; simp only [vals, Arg.val]
                  refine ⟨_, X, hCom _ _ _ _ ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
                  have hUnsatPu : pu ≠ 0#32 → (cnfOfClauses F_cur).Unsat := by
                    intro hpnz; rw [hPuEq] at hpnz
                    by_cases hr2 : res = 2#32
                    · exact hUnsat2 hr2
                    · simp [hr2] at hpnz
                  have hTblPu : pu = 0#32 → nSteps.toNat = 0 ∨
                      ∃ off, stepOffAddr = memBase + BitVec.ofNat 64 off ∧
                        CommitStepTableOk wmem memCap.toNat off nSteps.toNat F_cur
                          s.core.cur_vars := fun _ => hTbl
                  refine ⟨c, F0, F_cur, ext, s, wmem, memCap.toNat,
                    (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
                      cell64 (vmCtx + 16#64) memCap ⋆ R),
                    rfl, hInvW, hLev, memCap.isLt, hUnsatPu, hTblPu,
                    sep_cast hm3w (by ac_rfl), ?_⟩
                  intro r ext' s' m4 hInv' hr hLev' hFuel' hU20 hExt10 hm4
                  c0_hfast
                  have hm4' : (wasmMemBytes memBase wmem ⋆ (cell64 vmCtx memBase ⋆
                      cell64 (vmCtx + 8#64) memLen' ⋆ cell64 (vmCtx + 16#64) memCap ⋆
                      (FullM6HdrMem c ext' s' ⋆ R))) m4 := by
                    change (FullM6HdrMem c ext' s' ⋆ wasmMemBytes memBase wmem ⋆
                      (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
                        cell64 (vmCtx + 16#64) memCap ⋆ R)) m4 at hm4
                    exact sep_cast hm4 (by ac_rfl)
                  have hReg4 := XorGaussWp7.bytes_to_region hwlen hm4'
                  refine hk r ext' s' memLen' m4 hInv' hLenLe' hr hLev' hFuel' hU20 hExt10
                    ⟨hLenLeCap', ?_⟩
                  change (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
                    cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
                    (FullM6HdrMem c ext' s' ⋆ R)) m4
                  exact sep_cast hReg4 (by ac_rfl)
                · intro J hJ; c0_hfast
                  · have hr2 : res = 2#32 := by assumption
                    exact hJ 1#32 m3 ⟨rfl, by simp [hr2]⟩
                  · have hr2 : res ≠ 2#32 := by assumption
                    exact hJ 0#32 m3 ⟨rfl, by simp [hr2]⟩
        · refine hk 1#64 ext s memLen m1 hInv (Nat.le_refl _) (by simp) hLev
            (Nat.le_refl _) (by simp) (by simp) ⟨hLenLeCap, ?_⟩
          change (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
            cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
            (FullM6HdrMem c ext s ⋆ R)) m1
          exact sep_cast hm1 (by ac_rfl)
    · intro J hJ; c0_hfast
      · exact hJ 4294967295#64 m ⟨rfl, (by omega), (by omega), (by omega)⟩
      · exact hJ memLen m ⟨rfl, (by omega), (by omega), (by omega)⟩

public theorem vibesat_xorgauss_wasm_wp (Γ : Env) (_hDeps : Γ.Sat xorGaussDeps)
    (hSat : Γ.Sat xorGaussSpecs)
    (a : Tup Val [i64, i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost)
    (hPre : vibesatXorgaussWasmSpec a m Q X) :
    Func.wp Γ XorGaussWasm.Part2.vibesat_xorgauss_wasm_body a m Q X := by
  rcases a with ⟨h, vmCtx, ⟨⟩⟩
  obtain ⟨c, F0, ext, s, memBase, memLen, memCap, R, rfl, hvm, hInv, hLev, hMem, hk⟩ := hPre
  unfold Func.wp XorGaussWasm.Part2.vibesat_xorgauss_wasm_body; simp only
  have hFuel := hSat.has
    (e := ⟨"vibesat_xorgauss_wasm_fuel", [i64, i64, i64], [i64],
      vibesatXorgaussWasmFuelSpec, true⟩)
    (by simp [xorGaussSpecs]) (by xfree)
  unfold wp; simp only [vals, Arg.val]
  refine ⟨_, X, hFuel _ _ _ _ ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  refine ⟨c, F0, ext, s, memBase, memLen, memCap, R, rfl, hvm, (by decide), hInv, hLev, hMem, ?_⟩
  intro r ext' s' memLen' m' h1 h2 h3 h4 h5 h6 h7 h8
  c0_hfast
  exact hk r ext' s' memLen' m' h1 h2 h3 h4 h5 h6 h7 h8

public theorem xorGaussCert : SegCert xorGaussDeps XorGaussWasm.fns xorGaussSpecs := by
  intro Γ hDeps hSat
  exact
    ⟨ SpecEntry.Impl.of (vg_rd32_wp Γ)
    , SpecEntry.Impl.of (vg_wr32_wp Γ)
    , SpecEntry.Impl.of (vg_rd16_wp Γ)
    , SpecEntry.Impl.of (vg_wr16_wp Γ)
    , SpecEntry.Impl.of (vg_rd8_wp Γ)
    , SpecEntry.Impl.of (vg_wr8_wp Γ)
    , SpecEntry.Impl.of (vg_popcnt32_wp Γ)
    , SpecEntry.Impl.of (vg_expected_mask_wp Γ)
    , SpecEntry.Impl.of (vg_clear_marks_wp Γ)
    , SpecEntry.Impl.of (vibesat_export_vin1_wp Γ hDeps hSat)
    , SpecEntry.Impl.of (vg_check_base_recs_wp Γ hSat)
    , SpecEntry.Impl.of (vg_check_clause_evs_wp Γ hDeps hSat)
    , SpecEntry.Impl.of (vg_check_bin_evs_wp Γ hDeps hSat)
    , SpecEntry.Impl.of (vg_check_deriv_steps_wp Γ hDeps hSat)
    , SpecEntry.Impl.of (vibesat_verify_vxg1_wp Γ hDeps hSat)
    , SpecEntry.Impl.of (vibesat_commit_vxg1_wp Γ hDeps hSat)
    , SpecEntry.Impl.of (vibesat_xorgauss_wasm_fuel_wp Γ hDeps hSat)
    , SpecEntry.Impl.of (vibesat_xorgauss_wasm_wp Γ hDeps hSat)
    , trivial
    ⟩

end LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp8
