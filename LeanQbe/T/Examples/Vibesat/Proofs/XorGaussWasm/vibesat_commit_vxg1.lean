/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vibesat_commit_vxg1
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_popcnt32
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_binary
public import LeanQbe.T.Examples.Kissat.Spec.Watch.kissat_has_ternary
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_assign_unit
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_binary_clause
public import LeanQbe.T.Examples.Kissat.Spec.Clause.kissat_new_clause
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.CommitDeps
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.CommitCases
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas

/-!
# FrameCalc WP Soundness Proof for `vibesat_commit_vxg1`
(`Proofs.XorGaussWasm.vibesat_commit_vxg1`)

Verifies `Part2.vibesat_commit_vxg1_body` against `Spec.XorGaussWasm.vibesatCommitVxg1Spec`
over `SearchPrepMem` (`39` arrays + `M6HdrExt`) and `wasmMemBytes`, using `CommitDeps` and
`CommitCases` (`set_option framecalc.check true`, zero `Proof.*` imports, zero hub imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.C0Grind
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src

/-- WP soundness proof for `vibesat_commit_vxg1` against `vibesatCommitVxg1Spec`. -/
public theorem vibesat_commit_vxg1_wp (Γ : Env)
    (hAddU : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hHasB : Γ.Has "kissat_has_binary" hasBinarySpec)
    (hAddB : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hHasTern : Γ.Has "kissat_has_ternary" hasTernarySpec)
    (hAddC : Γ.Has "kissat_new_clause" newClauseSpec)
    (hPop : Γ.Has "vg_popcnt32" vgPopcnt32Spec)
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec) :
    ∀ xs m Q X, vibesatCommitVxg1Spec xs m Q X →
      Func.wp Γ XorGaussWasm.Part2.vibesat_commit_vxg1_body xs m Q X := by
  rintro ⟨hp, memBase, stepOffAddr, nSteps, provenUnsat, ⟨⟩⟩ m Q X hPre
  obtain ⟨F0, F_cur, h, ext, vs, wmem, memCap, R,
    hx, hCap, hUnsat, hTblCases, hm, hk⟩ := hPre
  unfold Func.wp XorGaussWasm.Part2.vibesat_commit_vxg1_body
  have hm0 := hm
  unfold SearchPrepMem FullHdr.At at hm0
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hpu : provenUnsat ≠ 0#32 := by assumption
        have hFcurU := hUnsat hpu
        have hF0U := hx.inv.witness.ext_sound.2 hFcurU
        have hinc := xgHdrInv_set_inconsistent_bounds hx
        exact hk 20#64 (h.set_inconsistent 1#64) ext vs _ hx.geom hinc.1
          hinc.2.1 hinc.2.2.1 (.inr (.inr (.inr rfl))) hinc.2.2.2.1
          (by rw [hinc.2.2.2.2]; exact Nat.le_refl _) (fun _ => hF0U)
          (fun hc => absurd hc (by decide)) (fun hc => absurd hc (by decide))
          (by
            try unfold SearchPrepMem FullHdr.At
            try rw [← ArrSet.congr_hdr hinc.1]
            exact sep_cast ‹_› (by ac_rfl))
    · ftactic =>
        exact hk 1#64 h ext vs m hx.geom rfl hx.bounds hx.lens (.inr (.inl rfl))
          hx.level0 (Nat.le_refl _) (fun hc => absurd hc (by decide))
          (fun _ => ⟨hx.inv.toSparse, hx.level0⟩) (fun hc => absurd hc (by decide))
          (by
            have hmU := hm
            try unfold SearchPrepMem FullHdr.At at hmU
            try unfold SearchPrepMem FullHdr.At
            exact sep_cast hmU (by ac_rfl))
    · ftactic =>
        have hp0 : provenUnsat = 0#32 := by assumption
        have hnPos : nSteps.toNat ≠ 0 := fun hz =>
          ‹nSteps ≠ 0#32› (BitVec.eq_of_toNat_eq (by simpa using hz))
        rcases hTblCases hp0 with h0 | ⟨off, hOff, hTbl⟩
        · exact absurd h0 hnPos
        · have ⟨hwlen, hStepBnd, hSteps⟩ := hTbl
          have hw64 : wmem.length < 2 ^ 64 := by omega
          have hmFold : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m := by
            have hmU := hm
            try unfold SearchPrepMem FullHdr.At at hmU
            try unfold SearchPrepMem FullHdr.At
            exact sep_cast hmU (by ac_rfl)
          refine wp_while_state (ts := [i32])
            (fun st : FullHdr × ArrVals × Nat => (BitVec.ofNat 32 st.2.2, ()))
            (fun st => nSteps.toNat - st.2.2)
            (fun st mCur =>
              h.CfgEq st.1 ∧ st.1.cur_vars = h.cur_vars ∧
              st.1.fuel.toNat ≤ h.fuel.toNat ∧ st.2.2 ≤ nSteps.toNat ∧
              XgHdrInv F0 F_cur hp st.1 ext st.2.1 ∧
              (SearchPrepMem hp st.1 ext st.2.1 ⋆ wasmMemBytes memBase wmem ⋆ R) mCur)
            ?_ ?_
          · intro J hJ
            sym =>
              fsteps_nogrp
              ftactic =>
                exact hJ (h, vs, 0) m
                  ⟨rfl, rfl, Nat.le_refl _, Nat.zero_le _, hx, hmFold⟩
          · rintro J ⟨hCur, vsCur, idx⟩ mCur
              ⟨hcfgCur, hcvCur, hflCur, hIdxLe, hxCur, hmCur⟩ hRec
            dsimp only at *
            c0_hfast_nogrp
            · have hN32 : nSteps.toNat < 2 ^ 32 := nSteps.isLt
              have hIdx32 : idx < 2 ^ 32 := by omega
              have hIdxLt : idx < nSteps.toNat := by
                simpa [Nat.mod_eq_of_lt hIdx32] using ‹idx % 2 ^ 32 < nSteps.toNat›
              have hStep := hSteps idx hIdxLt
              dsimp only [derivStepOutK, derivStepRhs, derivStepOutVars] at hStep
              obtain ⟨hOutK, hRhs, hScBnd, hPw, hVars, hXs⟩ := hStep
              have hmCurW : (wasmMemBytes memBase wmem ⋆
                  (SearchPrepMem hp hCur ext vsCur ⋆ R)) mCur := sep_cast hmCur (by ac_rfl)
              have hAddr0 : stepOffAddr + BitVec.setWidth 64 (BitVec.ofNat 32 idx) * 4 =
                  memBase + BitVec.ofNat 64 (off + 4 * idx) := by
                rw [hOff, BitVec.add_assoc]; congr 1
                apply BitVec.eq_of_toNat_eq
                simp [Nat.mul_comm, Nat.mod_eq_of_lt hIdx32]
              rw [wp_load]
              refine ⟨rdU32At wmem (off + 4 * idx),
                load_wmem_u32_at (by omega) hw64 hAddr0 hmCurW, ?_⟩
              c0_hfast_nogrp
              let sc := (rdU32At wmem (off + 4 * idx)).toNat
              have hSc64 : BitVec.setWidth 64 (rdU32At wmem (off + 4 * idx)) =
                  BitVec.ofNat 64 sc := by
                apply BitVec.eq_of_toNat_eq; simp [sc]
              have hSc4 : memBase + BitVec.setWidth 64 (rdU32At wmem (off + 4 * idx)) + 4 =
                  memBase + BitVec.ofNat 64 (sc + 4) := by
                rw [hSc64, BitVec.add_assoc]; congr 1
                apply BitVec.eq_of_toNat_eq
                simp [Nat.mod_eq_of_lt (by omega : sc + 4 < 2 ^ 64)]
              rw [wp_load]
              refine ⟨BitVec.truncate 16 (rdU16At wmem (sc + 4)),
                load_wmem_u16_at (by omega) hw64 hSc4 hmCurW, ?_⟩
              c0_hfast_nogrp
              have hSc6 : memBase + BitVec.setWidth 64 (rdU32At wmem (off + 4 * idx)) + 6 =
                  memBase + BitVec.ofNat 64 (sc + 6) := by
                rw [hSc64, BitVec.add_assoc]; congr 1
                apply BitVec.eq_of_toNat_eq
                simp [Nat.mod_eq_of_lt (by omega : sc + 6 < 2 ^ 64)]
              rw [wp_load]
              refine ⟨BitVec.ofNat 8 (rdU8 wmem (sc + 6)).toNat,
                load_wmem_u8_at (by omega) hw64 hSc6 hmCurW, ?_⟩
              c0_hfast_nogrp
              have hSc7 : memBase + BitVec.setWidth 64 (rdU32At wmem (off + 4 * idx)) + 7 =
                  memBase + BitVec.ofNat 64 (sc + 7) := by
                rw [hSc64, BitVec.add_assoc]; congr 1
                apply BitVec.eq_of_toNat_eq
                simp [Nat.mod_eq_of_lt (by omega : sc + 7 < 2 ^ 64)]
              rw [wp_load]
              refine ⟨BitVec.ofNat 8 (rdU8 wmem (sc + 7)).toNat,
                load_wmem_u8_at (by omega) hw64 hSc7 hmCurW, ?_⟩
              c0_hfast_nogrp
              have hSc8 : memBase + BitVec.setWidth 64 (rdU32At wmem (off + 4 * idx)) + 8 =
                  memBase + BitVec.ofNat 64 (sc + 8) := by
                rw [hSc64, BitVec.add_assoc]; congr 1
                apply BitVec.eq_of_toNat_eq
                simp [Nat.mod_eq_of_lt (by omega : sc + 8 < 2 ^ 64)]
              rw [wp_load]
              refine ⟨BitVec.ofNat 8 (rdU8 wmem (sc + 8)).toNat,
                load_wmem_u8_at (by omega) hw64 hSc8 hmCurW, ?_⟩
              c0_hfast_nogrp
              refine wp_join_state (ts := []) (fun _ : Unit => ())
                (fun _ mJ =>
                  ∃ hJ vsJ, h.CfgEq hJ ∧ hJ.cur_vars = h.cur_vars ∧
                    hJ.fuel.toNat ≤ h.fuel.toNat ∧
                    XgHdrInv F0 F_cur hp hJ ext vsJ ∧
                    (SearchPrepMem hp hJ ext vsJ ⋆ wasmMemBytes memBase wmem ⋆ R) mJ) ?_ ?_
              · intro _ _ mJ ⟨hJ, vsJ, hcfgJ, hcvJ, hflJ, hxJ, hmJ⟩
                c0_hfast_nogrp
                have hIdx1 : BitVec.ofNat 32 idx + 1 = BitVec.ofNat 32 (idx + 1) := by
                  apply BitVec.eq_of_toNat_eq
                  simp [Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 32)]
                rw [hIdx1]
                exact hRec (hJ, vsJ, idx + 1) mJ
                  (Nat.sub_lt_sub_left hIdxLt (Nat.lt_succ_self idx))
                  ⟨hcfgJ, hcvJ, hflJ, Nat.succ_le_of_lt hIdxLt, hxJ, hmJ⟩
              · intro _Js hJs
                c0_hfast_nogrp
                · let nSrcs := (rdU16At wmem (sc + 4)).toNat
                  let outK := (rdU8 wmem (sc + 6)).toNat
                  let rhsBV : BitVec 8 := BitVec.ofNat 8 (rdU8 wmem (sc + 7)).toNat
                  let ovOff := sc + 12 + 4 * nSrcs
                  let ovAddr := memBase + BitVec.ofNat 64 ovOff
                  have hScBndL : sc + 12 + 4 * (nSrcs + outK) ≤ memCap := hScBnd
                  have hPwL : List.Pairwise (· < ·)
                      (List.map (fun t => (rdU32At wmem (ovOff + 4 * t)).toNat)
                        (List.range outK)) := hPw
                  have hVarsL : ∀ v ∈ List.map
                      (fun t => (rdU32At wmem (ovOff + 4 * t)).toNat)
                      (List.range outK), v < h.cur_vars.toNat := hVars
                  have hXsL : XorVarsSound (cnfOfClauses F_cur)
                      (List.map (fun t => (rdU32At wmem (ovOff + 4 * t)).toNat)
                        (List.range outK))
                      ((BitVec.ofNat 8 (rdU8 wmem (sc + 7)).toNat) == 1#8) := hXs
                  have hRhsEq : BitVec.ofNat 8 (rdU8 wmem (sc + 7)).toNat = rhsBV := rfl
                  have hRhsBnd : rhsBV.toNat ≤ 1 := hRhs
                  have hRhsBool :
                      (BitVec.ofNat 8 (rdU8 wmem (sc + 7)).toNat == 1#8) =
                        (rhsBV == 1#8) := rfl
                  have hOvAddrEq :
                      memBase + BitVec.setWidth 64 (rdU32At wmem (off + 4 * idx)) + 12 +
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
                  refine wp_join_state (ts := []) (fun _ : Unit => ())
                    (fun _ mJ =>
                      ∃ hJ vsJ, h.CfgEq hJ ∧ hJ.cur_vars = h.cur_vars ∧
                        hJ.fuel.toNat ≤ h.fuel.toNat ∧
                        XgHdrInv F0 F_cur hp hJ ext vsJ ∧
                        (SearchPrepMem hp hJ ext vsJ ⋆ wasmMemBytes memBase wmem ⋆ R) mJ)
                    ?_ ?_
                  · intro _ _ mJ hJ; c0_hfast_nogrp; exact hJs () mJ hJ
                  · intro _Js1 hJs1
                    c0_hfast_nogrp
                    · have hK1 : outK = 1 := by
                        have hc1 : BitVec.setWidth 32
                            (BitVec.ofNat 8 (rdU8 wmem (sc + 6)).toNat) = 1 := by
                          assumption
                        have := congrArg BitVec.toNat hc1; simp at this; exact this
                      have hOv1 : ovOff + 4 ≤ wmem.length := by
                        dsimp only [ovOff]; have := hScBndL; rw [hK1] at this; omega
                      have hV0lt : (rdU32At wmem ovOff).toNat < hCur.cur_vars.toNat := by
                        rw [hcvCur]; exact hVarsL _ (by simp [hK1, List.range_one])
                      have hXs1 : XorVarsSound (cnfOfClauses F_cur)
                          [(rdU32At wmem ovOff).toNat] (rhsBV == 1#8) := by
                        rw [← hRhsBool]; simpa [hK1, List.range_one] using hXsL
                      rw [hOvAddrEq]
                      exact vg_commit_case_unit_wp hAddU hxCur hw64 hOv1 rfl hRhsBnd
                        hV0lt hXs1 hmCur
                        (fun h' vs' m' hcfg1' hcv1' hfl1' hx' hm' =>
                          hJs1 () m' ⟨h', vs', FullHdr.CfgEq.trans hcfgCur hcfg1',
                            hcv1'.trans hcvCur,
                            (by rw [hfl1']; exact hflCur), hx', hm'⟩)
                        (fun h' ext' vs' m' hcfg1' hb' hl' hcl' hfl' hm6' hF0U hm' =>
                          hk 20#64 h' ext' vs' m' hm6' (FullHdr.CfgEq.trans hcfgCur hcfg1')
                            hb' hl' (.inr (.inr (.inr rfl))) hcl'
                            (Nat.le_trans hfl' hflCur) (fun _ => hF0U)
                            (fun hc => absurd hc (by decide))
                            (fun hc => absurd hc (by decide)) hm')
                    · refine wp_join_state (ts := []) (fun _ : Unit => ())
                        (fun _ mJ =>
                          ∃ hJ vsJ, h.CfgEq hJ ∧ hJ.cur_vars = h.cur_vars ∧
                            hJ.fuel.toNat ≤ h.fuel.toNat ∧
                            XgHdrInv F0 F_cur hp hJ ext vsJ ∧
                            (SearchPrepMem hp hJ ext vsJ ⋆
                              wasmMemBytes memBase wmem ⋆ R) mJ) ?_ ?_
                      · intro _ _ mJ hJ; c0_hfast_nogrp; exact hJs1 () mJ hJ
                      · intro _Js2 hJs2
                        c0_hfast_nogrp
                        · have hK2 : outK = 2 := by
                            have hc2 : BitVec.setWidth 32
                                (BitVec.ofNat 8 (rdU8 wmem (sc + 6)).toNat) = 2 := by
                              assumption
                            have := congrArg BitVec.toNat hc2; simp at this; exact this
                          have hOv2 : ovOff + 8 ≤ wmem.length := by
                            dsimp only [ovOff]; have := hScBndL; rw [hK2] at this; omega
                          have hR2 : List.range 2 = [0, 1] := by decide
                          have hV0lt : (rdU32At wmem ovOff).toNat < hCur.cur_vars.toNat := by
                            rw [hcvCur]; exact hVarsL _ (by simp [hK2, hR2])
                          have hV1lt :
                              (rdU32At wmem (ovOff + 4)).toNat < hCur.cur_vars.toNat := by
                            rw [hcvCur]; exact hVarsL _ (by simp [hK2, hR2])
                          have hXs2 : XorVarsSound (cnfOfClauses F_cur)
                              [(rdU32At wmem ovOff).toNat, (rdU32At wmem (ovOff + 4)).toNat]
                              (rhsBV == 1#8) := by
                            rw [← hRhsBool]; simpa [hK2, hR2] using hXsL
                          rw [hOvAddrEq]
                          exact vg_commit_case_bin_wp hHasB hAddB hxCur hw64 hOv2 rfl hRhsBnd
                            hV0lt hV1lt hXs2 hmCur
                            (fun h' vs' m' hcfg1' hcv1' hfl1' hx' hm' =>
                              hJs2 () m' ⟨h', vs', FullHdr.CfgEq.trans hcfgCur hcfg1',
                                hcv1'.trans hcvCur,
                                (by rw [hfl1']; exact hflCur), hx', hm'⟩)
                            (fun r h' ext' vs' m' hcfg1' hb' hl' hr hcl' hfl' hm6' h20 hm' =>
                              hk r h' ext' vs' m' hm6' (FullHdr.CfgEq.trans hcfgCur hcfg1')
                                hb' hl' (by rcases hr with rfl | rfl <;> simp) hcl'
                                (Nat.le_trans hfl' hflCur) h20
                                (fun h1 => by rcases hr with rfl | rfl <;> cases h1)
                                (fun h10 => by rcases hr with rfl | rfl <;> cases h10) hm')
                        · refine wp_join_state (ts := []) (fun _ : Unit => ())
                            (fun _ mJ =>
                              ∃ hJ vsJ, h.CfgEq hJ ∧ hJ.cur_vars = h.cur_vars ∧
                                hJ.fuel.toNat ≤ h.fuel.toNat ∧
                                XgHdrInv F0 F_cur hp hJ ext vsJ ∧
                                (SearchPrepMem hp hJ ext vsJ ⋆
                                  wasmMemBytes memBase wmem ⋆ R) mJ) ?_ ?_
                          · intro _ _ mJ hJ; c0_hfast_nogrp; exact hJs2 () mJ hJ
                          · intro _Js3 hJs3
                            refine wp_join_state (ts := []) (fun _ : Unit => ())
                              (fun _ mC => mC = mCur ∧ (outK = 3 ∨ outK = 4)) ?_ ?_
                            · intro _ _ mC ⟨rfl, hK34⟩
                              c0_hfast_nogrp
                              let outK32 : BitVec 32 :=
                                BitVec.setWidth 32 (BitVec.ofNat 8 (rdU8 wmem (sc + 6)).toNat)
                              let ovs := List.map
                                (fun t => (rdU32At wmem (ovOff + 4 * t)).toNat)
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
                              have hVars' : ∀ v ∈ ovs, v < hCur.cur_vars.toNat := by
                                intro v hv; rw [hcvCur]; exact hVarsL v hv
                              have hXs' : XorVarsSound (cnfOfClauses F_cur) ovs
                                  (rhsBV == 1#8) := by
                                rw [← hRhsBool]; exact hXsL
                              have hTmpEq : h.tmp_lits = hCur.tmp_lits :=
                                (congrArg FullHdrCfg.tmp_lits hcfgCur).symm
                              rw [hOvAddrEq, hTmpEq]
                              exact vg_commit_case_clause_loop_wp hHasTern hAddC hPop hxCur hw64
                                hOv34 rfl hK34 hRhsBnd hOutK32 rfl rfl hOvsLen hOvsGet hPw'
                                hVars' hXs' hmCur
                                (fun h' vs' m' hcfg1' hcv1' hfl1' hx' hm' =>
                                  hJs3 () m' ⟨h', vs', FullHdr.CfgEq.trans hcfgCur hcfg1',
                                    hcv1'.trans hcvCur,
                                    (by rw [hfl1']; exact hflCur), hx', hm'⟩)
                                (fun h' ext' vs' m' hcfg1' hb' hl' hcl' hfl' hm6' hsp' hm' =>
                                  hk 1#64 h' ext' vs' m' hm6' (FullHdr.CfgEq.trans hcfgCur hcfg1')
                                    hb' hl' (.inr (.inl rfl)) hcl'
                                    (Nat.le_trans hfl' hflCur)
                                    (fun hc => absurd hc (by decide))
                                    (fun _ => ⟨hsp', hcl'⟩)
                                    (fun hc => absurd hc (by decide)) hm')
                            · intro _JsC hJsC
                              c0_hfast_nogrp
                              · have hK3 : outK = 3 := by
                                  have hc3 : BitVec.setWidth 32
                                      (BitVec.ofNat 8 (rdU8 wmem (sc + 6)).toNat) = 3 := by
                                    assumption
                                  have := congrArg BitVec.toNat hc3; simp at this; exact this
                                exact hJsC () mCur ⟨rfl, Or.inl hK3⟩
                              · have hK4 : outK = 4 := by
                                  have hc4 : BitVec.setWidth 32
                                      (BitVec.ofNat 8 (rdU8 wmem (sc + 6)).toNat) = 4 := by
                                    assumption
                                  have := congrArg BitVec.toNat hc4; simp at this; exact this
                                exact hJsC () mCur ⟨rfl, Or.inr hK4⟩
                              · exact hJs3 () mCur ⟨hCur, vsCur, hcfgCur, hcvCur, hflCur,
                                  hxCur, hmCur⟩
                · exact hJs () mCur ⟨hCur, vsCur, hcfgCur, hcvCur, hflCur, hxCur, hmCur⟩
                · exact hJs () mCur ⟨hCur, vsCur, hcfgCur, hcvCur, hflCur, hxCur, hmCur⟩
            · exact vg_commit_tail_wp hProp hxCur hmCur
                fun r h' ext' vs' m' hm6' hc' hb' hl' hr hcl' hfl' h20 h1 h10 hm' =>
                  hk r h' ext' vs' m' hm6' (FullHdr.CfgEq.trans hcfgCur hc') hb' hl' hr hcl'
                    (Nat.le_trans hfl' hflCur) h20 h1 h10 hm'

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
