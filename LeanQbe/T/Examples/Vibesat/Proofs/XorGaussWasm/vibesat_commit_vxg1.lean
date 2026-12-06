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
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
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
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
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

local macro "vgCommitCl" : term => `(vg_commit_case_clause_loop_wp)

c0_subexpr! vgCommitInner from XorGaussWasm.Part2.vibesat_commit_vxg1.body at
  [letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, loadSkip 1, group, body 0,
   letSkip 1, jnzT, letSkip 3, loadSkip 1, letSkip 3, loadSkip 1,
   letSkip 2, loadSkip 1, letSkip 2, loadSkip 1, letSkip 2, loadSkip 1,
   letSkip 1, group, entry]

private theorem vg_commit_inner_wp {Γ : Env}
    (hAddU : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hHasB : Γ.Has "kissat_has_binary" hasBinarySpec)
    (hAddB : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hHasTern : Γ.Has "kissat_has_ternary" hasTernarySpec)
    (hAddC : Γ.Has "kissat_new_clause" newClauseSpec)
    (hPop : Γ.Has "vg_popcnt32" vgPopcnt32Spec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp memBase stepOffAddr : BitVec 64} {nSteps provenUnsat : BitVec 32}
    {h hCur : FullHdr} {ext : List (BitVec 64)} {vsCur : ArrVals}
    {wmem : List UInt8} {memCap off idx : Nat} {R : Mem 64 → Prop}
    {mCur : Mem 64} {Q : Post [i64]} {X : XPost} {Js : Cont []}
    (hw64 : wmem.length < 2 ^ 64)
    (hcfgCur : h.CfgEq hCur) (hcvCur : hCur.cur_vars = h.cur_vars)
    (hflCur : hCur.fuel.toNat ≤ h.fuel.toNat) (hxCur : XgHdrInv F0 F_cur hp hCur ext vsCur)
    (hmCurF : (SearchPrepMem hp hCur ext vsCur ⋆ wasmMemBytes memBase wmem ⋆ R) mCur)
    (hTbl : CommitStepTableOk wmem memCap off nSteps.toNat F_cur h.cur_vars.toNat)
    (hIdxLt : idx < nSteps.toNat)
    (hJs : ∀ u mJ, (∃ hJ vsJ, h.CfgEq hJ ∧ hJ.cur_vars = h.cur_vars ∧
        hJ.fuel.toNat ≤ h.fuel.toNat ∧ XgHdrInv F0 F_cur hp hJ ext vsJ ∧
        (SearchPrepMem hp hJ ext vsJ ⋆ wasmMemBytes memBase wmem ⋆ R) mJ) → Js u mJ)
    (hk : ∀ (r : BitVec 64) h' ext' vs' m', M6Geom hp ext' → h.CfgEq h' →
      SearchHdrBounds h' → ArrLensOk h' preprocessArrs vs' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
      h'.cur_level = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
      (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
      (SearchPrepMem hp h' ext' vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → Q (r, ()) m') :
    let sc := (rdU32At wmem (off + 4 * idx)).toNat
    let scW := BitVec.setWidth 64 (rdU32At wmem (off + 4 * idx))
    wp Γ Q X
      (vgCommitInner hp memBase stepOffAddr nSteps provenUnsat h.tmp_lits
        (memBase + scW)
        (BitVec.setWidth 32 (BitVec.truncate 16 (rdU16At wmem (sc + 4))))
        (BitVec.setWidth 32 (BitVec.ofNat 8 (rdU8 wmem (sc + 6)).toNat))
        (BitVec.setWidth 32 (BitVec.ofNat 8 (rdU8 wmem (sc + 7)).toNat))
        (BitVec.setWidth 32 (BitVec.ofNat 8 (rdU8 wmem (sc + 8)).toNat))
        (Js, ())) mCur := by
  intro sc scW
  have ⟨hwlen, _, hSteps⟩ := hTbl
  have hStep := hSteps idx hIdxLt
  dsimp only [derivStepOutK, derivStepRhs, derivStepOutVars] at hStep
  obtain ⟨_hOutK, hRhs, hScBnd, hPw, hVars, hXs⟩ := hStep
  have hSc64 : scW = BitVec.ofNat 64 sc := by
    apply BitVec.eq_of_toNat_eq; simp [scW, sc]
  unfold vgCommitInner
  sym =>
    fsteps_nogrp
    · ftactic =>
        let nSrcs := (rdU16At wmem (sc + 4)).toNat
        let outK := (rdU8 wmem (sc + 6)).toNat
        let rhsBV : BitVec 8 := BitVec.ofNat 8 (rdU8 wmem (sc + 7)).toNat
        let ovOff := sc + 12 + 4 * nSrcs
        let ovAddr := memBase + BitVec.ofNat 64 ovOff
        change rhsBV.toNat ≤ 1 at hRhs
        change sc + 12 + 4 * (nSrcs + outK) ≤ memCap at hScBnd
        change List.Pairwise (· < ·)
          (List.map (fun t => (rdU32At wmem (ovOff + 4 * t)).toNat) (List.range outK)) at hPw
        change ∀ v ∈ List.map (fun t => (rdU32At wmem (ovOff + 4 * t)).toNat) (List.range outK),
          v < h.cur_vars.toNat at hVars
        have hXs : XorVarsSound (cnfOfClauses F_cur)
            (List.map (fun t => (rdU32At wmem (ovOff + 4 * t)).toNat) (List.range outK))
            (rhsBV == 1#8) :=
          Eq.mp (congrArg (XorVarsSound _ _)
            (congrArg (· == 1#8) (BitVec.eq_of_toNat_eq (by simp [rhsBV, sc])))) hXs
        have hRhsBool : (rhsBV == 1#8) = (rhsBV == 1#8) := rfl
        have hOvAddrEq :
            memBase + scW + 12 +
              BitVec.setWidth 64 (BitVec.setWidth 32
                (BitVec.truncate 16 (rdU16At wmem (sc + 4)))) * 4 = ovAddr := by
          dsimp only [ovAddr, ovOff]
          rw [hSc64, BitVec.add_assoc memBase, BitVec.add_assoc memBase]
          congr 1; apply BitVec.eq_of_toNat_eq
          have h16 := trunc16_rdU16At_toNat wmem (sc + 4)
          have h16_64 :
              (BitVec.setWidth 64 (BitVec.setWidth 32
                (BitVec.truncate 16 (rdU16At wmem (sc + 4))))).toNat = nSrcs := by
            rw [BitVec.toNat_setWidth, h16]; exact Nat.mod_eq_of_lt (by omega)
          have h12 : (12 : BitVec 64).toNat = 12 := rfl
          have h4 : (4 : BitVec 64).toNat = 4 := rfl
          have : sc < 2 ^ 32 := (rdU32At _ _).isLt
          simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h16_64, h12, h4]
          dsimp only [sc] at *; omega
        let JoinInv := fun (_ : Unit) mJ =>
          ∃ hJ vsJ, h.CfgEq hJ ∧ hJ.cur_vars = h.cur_vars ∧ hJ.fuel.toNat ≤ h.fuel.toNat ∧
            XgHdrInv F0 F_cur hp hJ ext vsJ ∧
            (SearchPrepMem hp hJ ext vsJ ⋆ wasmMemBytes memBase wmem ⋆ R) mJ
        refine wp_join_state (ts := []) (fun _ : Unit => ()) JoinInv ?_ ?_
        · intro _ _ mJ hJ
          rw [Blocks.get_here]; exact hJs () mJ hJ
        · intro _Js1 hJs1
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hK1 : outK = 1 := by
                  have hc1 : BitVec.setWidth 32
                      (BitVec.ofNat 8 (rdU8 wmem (sc + 6)).toNat) = 1 := by assumption
                  simpa using congrArg BitVec.toNat hc1
                have hOv1 : ovOff + 4 ≤ wmem.length := by
                  dsimp only [ovOff]; have := hScBnd; rw [hK1] at this; omega
                have hV0lt : (rdU32At wmem ovOff).toNat < hCur.cur_vars.toNat := by
                  rw [hcvCur]; exact hVars _ (by simp [hK1, List.range_one])
                have hXs1 : XorVarsSound (cnfOfClauses F_cur)
                    [(rdU32At wmem ovOff).toNat] (rhsBV == 1#8) := by
                  rw [← hRhsBool]; simpa [hK1, List.range_one] using hXs
                rw [hOvAddrEq]
                exact vg_commit_case_unit_wp hAddU hxCur hw64 hOv1 rfl hRhs hV0lt hXs1 hmCurF
                  (fun h' vs' m' hc1' hcv1' hfl1' hx' hm' =>
                    hJs1 () m' ⟨h', vs', FullHdr.CfgEq.trans hcfgCur hc1',
                      hcv1'.trans hcvCur, hfl1' ▸ hflCur, hx', hm'⟩)
                  (fun h' ext' vs' m' hc1' hb' hl' hcl' hfl' hm6' hF0U hm' =>
                    hk 20#64 h' ext' vs' m' hm6' (FullHdr.CfgEq.trans hcfgCur hc1')
                      hb' hl' (.inr (.inr (.inr rfl))) hcl' (Nat.le_trans hfl' hflCur)
                      (fun _ => hF0U) (fun hc => absurd hc (by decide))
                      (fun hc => absurd hc (by decide)) hm')
            · ftactic =>
                refine wp_join_state (ts := []) (fun _ : Unit => ()) JoinInv ?_ ?_
                · intro _ _ mJ hJ
                  rw [Blocks.get_here]; exact hJs1 () mJ hJ
                · intro _Js2 hJs2
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hK2 : outK = 2 := by
                          have hc2 : BitVec.setWidth 32
                              (BitVec.ofNat 8 (rdU8 wmem (sc + 6)).toNat) = 2 := by assumption
                          simpa using congrArg BitVec.toNat hc2
                        have hOv2 : ovOff + 8 ≤ wmem.length := by
                          dsimp only [ovOff]; have := hScBnd; rw [hK2] at this; omega
                        have hR2 : List.range 2 = [0, 1] := rfl
                        have hV0lt : (rdU32At wmem ovOff).toNat < hCur.cur_vars.toNat := by
                          rw [hcvCur]; exact hVars _ (by simp [hK2, hR2])
                        have hV1lt : (rdU32At wmem (ovOff + 4)).toNat < hCur.cur_vars.toNat := by
                          rw [hcvCur]; exact hVars _ (by simp [hK2, hR2])
                        have hXs2 : XorVarsSound (cnfOfClauses F_cur)
                            [(rdU32At wmem ovOff).toNat, (rdU32At wmem (ovOff + 4)).toNat]
                            (rhsBV == 1#8) := by
                          rw [← hRhsBool]; simpa [hK2, hR2] using hXs
                        rw [hOvAddrEq]
                        exact vg_commit_case_bin_wp hHasB hAddB hxCur hw64 hOv2 rfl hRhs
                          hV0lt hV1lt hXs2 hmCurF
                          (fun h' vs' m' hc1' hcv1' hfl1' hx' hm' =>
                            hJs2 () m' ⟨h', vs', FullHdr.CfgEq.trans hcfgCur hc1',
                              hcv1'.trans hcvCur, hfl1' ▸ hflCur, hx', hm'⟩)
                          (fun r h' ext' vs' m' hc1' hb' hl' hr hcl' hfl' hm6' h20 hm' =>
                            hk r h' ext' vs' m' hm6' (FullHdr.CfgEq.trans hcfgCur hc1') hb' hl'
                              (by rcases hr with rfl | rfl <;> simp)
                              hcl' (Nat.le_trans hfl' hflCur) h20
                              (fun h1 => by rcases hr with rfl | rfl <;> cases h1)
                              (fun h10 => by rcases hr with rfl | rfl <;> cases h10) hm')
                    · ftactic =>
                        refine wp_join_state (ts := []) (fun _ : Unit => ()) JoinInv ?_ ?_
                        · intro _ _ mJ hJ
                          rw [Blocks.get_here]; exact hJs2 () mJ hJ
                        · intro _Js3 hJs3
                          refine wp_join_state (ts := []) (fun _ : Unit => ())
                            (fun _ mC => mC = mCur ∧ (outK = 3 ∨ outK = 4)) ?_ ?_
                          · intro _ _ mC ⟨rfl, hK34⟩
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                let outK32 : BitVec 32 :=
                                  BitVec.setWidth 32 (BitVec.ofNat 8 (rdU8 wmem (sc + 6)).toNat)
                                let ovs := List.map
                                  (fun t => (rdU32At wmem (ovOff + 4 * t)).toNat)
                                  (List.range outK)
                                have hOutK32 : outK32 = BitVec.ofNat 32 outK := by
                                  apply BitVec.eq_of_toNat_eq; simp [outK32, outK]
                                have hOv34 : ovOff + 4 * outK ≤ wmem.length := by
                                  dsimp only [ovOff]; have := hScBnd; omega
                                have hVars' : ∀ v ∈ ovs, v < hCur.cur_vars.toNat :=
                                  fun v hv => hcvCur ▸ hVars v hv
                                have hXs' : XorVarsSound (cnfOfClauses F_cur) ovs
                                    (rhsBV == 1#8) := hRhsBool ▸ hXs
                                have hTmpEq : h.tmp_lits = hCur.tmp_lits :=
                                  (congrArg FullHdrCfg.tmp_lits hcfgCur).symm
                                rw [hOvAddrEq, hTmpEq]
                                exact vgCommitCl hHasTern hAddC hPop hxCur hw64 hOv34 rfl hK34
                                  hRhs hOutK32 rfl rfl (by simp)
                                  (fun j hj => by simp [List.getElem?_map, List.getElem?_range hj])
                                  hPw hVars' hXs' hmCurF
                                  (fun h' vs' m' hc1' hcv1' hfl1' hx' hm' =>
                                    hJs3 () m' ⟨h', vs', FullHdr.CfgEq.trans hcfgCur hc1',
                                      hcv1'.trans hcvCur, hfl1' ▸ hflCur, hx', hm'⟩)
                                  (fun h' ext' vs' m' hc1' hb' hl' hcl' hfl' hm6' hsp' hm' =>
                                    hk 1#64 h' ext' vs' m' hm6'
                                      (FullHdr.CfgEq.trans hcfgCur hc1') hb' hl'
                                      (.inr (.inl rfl)) hcl' (Nat.le_trans hfl' hflCur)
                                      (fun hc => absurd hc (by decide))
                                      (fun _ => ⟨hsp', hcl'⟩)
                                      (fun hc => absurd hc (by decide)) hm')
                          · intro _JsC hJsC
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hK3 : outK = 3 := by
                                    have hc3 : BitVec.setWidth 32
                                        (BitVec.ofNat 8 (rdU8 wmem (sc + 6)).toNat) = 3 := by
                                      assumption
                                    simpa using congrArg BitVec.toNat hc3
                                  exact hJsC () mCur ⟨rfl, Or.inl hK3⟩
                              · ftactic =>
                                  have hK4 : outK = 4 := by
                                    have hc4 : BitVec.setWidth 32
                                        (BitVec.ofNat 8 (rdU8 wmem (sc + 6)).toNat) = 4 := by
                                      assumption
                                    simpa using congrArg BitVec.toNat hc4
                                  exact hJsC () mCur ⟨rfl, Or.inr hK4⟩
                              · ftactic =>
                                  exact hJs3 () mCur ⟨hCur, vsCur, hcfgCur, hcvCur, hflCur,
                                    hxCur, hmCurF⟩
    · ftactic =>
        exact ⟨hCur, vsCur, hcfgCur, hcvCur, hflCur, hxCur, hmCurF⟩
    · ftactic =>
        exact ⟨hCur, vsCur, hcfgCur, hcvCur, hflCur, hxCur, hmCurF⟩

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
  change BitVec 64 at hp memBase stepOffAddr
  change BitVec 32 at nSteps provenUnsat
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
            rw [← ArrSet.congr_hdr hinc.1,
              show swpSchedRegion (h.set_inconsistent 1#64) = swpSchedRegion h from rfl]
            framecalc)
    · ftactic =>
        exact hk 1#64 h ext vs m hx.geom rfl hx.bounds hx.lens (.inr (.inl rfl))
          hx.level0 (Nat.le_refl _) (fun hc => absurd hc (by decide))
          (fun _ => ⟨hx.inv.toSparse, hx.level0⟩) (fun hc => absurd hc (by decide))
          (by framecalc using hm)
    · ftactic =>
        have hp0 : provenUnsat = 0#32 := by assumption
        have hnPos : nSteps.toNat ≠ 0 := fun hz =>
          ‹nSteps ≠ 0#32› (BitVec.eq_of_toNat_eq (by simpa using hz))
        rcases hTblCases hp0 with h0 | ⟨off, hOff, hTbl⟩
        · exact absurd h0 hnPos
        · have ⟨hwlen, hStepBnd, hSteps⟩ := hTbl
          have hw64 : wmem.length < 2 ^ 64 := by omega
          have hmFold : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m := by
            framecalc using hm
          let St := FullHdr × ArrVals × Nat
          fwhile (proj := fun st : St => (BitVec.ofNat 32 st.2.2, ()))
            (μ := fun st : St => nSteps.toNat - st.2.2)
            (inv := fun st : St =>
              h.CfgEq st.1 ∧ st.1.cur_vars = h.cur_vars ∧
              st.1.fuel.toNat ≤ h.fuel.toNat ∧ st.2.2 ≤ nSteps.toNat ∧
              XgHdrInv F0 F_cur hp st.1 ext st.2.1)
            (mem := fun st : St => SearchPrepMem hp st.1 ext st.2.1)
            (R := wasmMemBytes memBase wmem ⋆ R)
          · rename_i J hJ
            exact hJ (h, vs, 0) m
              ⟨rfl, rfl, Nat.le_refl _, Nat.zero_le _, hx⟩ (by framecalc using hmFold)
          · rename_i J st mCur hInv hmCur hRec
            rcases st with ⟨hCur, vsCur, idx⟩
            rcases hInv with ⟨hcfgCur, hcvCur, hflCur, hIdxLe, hxCur⟩
            dsimp only [Prod.fst, Prod.snd] at hcfgCur hcvCur hflCur hIdxLe hxCur hmCur
            have hmCurF : (SearchPrepMem hp hCur ext vsCur ⋆ wasmMemBytes memBase wmem ⋆ R) mCur :=
              by framecalc using hmCur
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hN32 : nSteps.toNat < 2 ^ 32 := nSteps.isLt
                  have hIdx32 : idx < 2 ^ 32 := by omega
                  have hIdxLt : idx < nSteps.toNat := by
                    simpa [Nat.mod_eq_of_lt hIdx32] using ‹idx % 2 ^ 32 < nSteps.toNat›
                  have hStep := hSteps idx hIdxLt
                  dsimp only [derivStepOutK, derivStepRhs, derivStepOutVars] at hStep
                  obtain ⟨hOutK, hRhs, hScBnd, hPw, hVars, hXs⟩ := hStep
                  have hmCurW : (wasmMemBytes memBase wmem ⋆
                      (SearchPrepMem hp hCur ext vsCur ⋆ R)) mCur := by framecalc using hmCurF
                  have hAddr0 : stepOffAddr + BitVec.setWidth 64 (BitVec.ofNat 32 idx) * 4 =
                      memBase + BitVec.ofNat 64 (off + 4 * idx) := by
                    rw [hOff, BitVec.add_assoc]; congr 1
                    apply BitVec.eq_of_toNat_eq
                    simp [Nat.mul_comm, Nat.mod_eq_of_lt hIdx32]
                  rw [wp_load]
                  refine ⟨rdU32At wmem (off + 4 * idx),
                    load_wmem_u32_at (by omega) hw64 hAddr0 hmCurW, ?_⟩
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      let sc := (rdU32At wmem (off + 4 * idx)).toNat
                      let scW := BitVec.setWidth 64 (rdU32At wmem (off + 4 * idx))
                      have hSc64 : scW = BitVec.ofNat 64 sc := by
                        apply BitVec.eq_of_toNat_eq; simp [scW, sc]
                      have hScOff : ∀ k, sc + k < 2 ^ 64 →
                          memBase + scW + BitVec.ofNat 64 k = memBase + BitVec.ofNat 64 (sc + k) :=
                        fun k hk => by
                          rw [hSc64, BitVec.add_assoc]; congr 1
                          apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt hk]
                      rw [wp_load]
                      refine ⟨BitVec.truncate 16 (rdU16At wmem (sc + 4)),
                        load_wmem_u16_at (by omega) hw64 (hScOff 4 (by omega)) hmCurW, ?_⟩
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          rw [wp_load]
                          refine ⟨BitVec.ofNat 8 (rdU8 wmem (sc + 6)).toNat,
                            load_wmem_u8_at (by omega) hw64 (hScOff 6 (by omega)) hmCurW, ?_⟩
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              rw [wp_load]
                              refine ⟨BitVec.ofNat 8 (rdU8 wmem (sc + 7)).toNat,
                                load_wmem_u8_at (by omega) hw64 (hScOff 7 (by omega)) hmCurW, ?_⟩
                              sym =>
                                fsteps_nogrp
                                ftactic =>
                                  rw [wp_load]
                                  refine ⟨BitVec.ofNat 8 (rdU8 wmem (sc + 8)).toNat,
                                    load_wmem_u8_at (by omega) hw64 (hScOff 8 (by omega)) hmCurW,
                                    ?_⟩
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine wp_join_state (ts := []) (fun _ : Unit => ())
                                        (fun _ mJ =>
                                          ∃ hJ vsJ, h.CfgEq hJ ∧ hJ.cur_vars = h.cur_vars ∧
                                            hJ.fuel.toNat ≤ h.fuel.toNat ∧
                                            XgHdrInv F0 F_cur hp hJ ext vsJ ∧
                                            (SearchPrepMem hp hJ ext vsJ ⋆
                                              wasmMemBytes memBase wmem ⋆ R) mJ) ?_ ?_
                                      · intro _ _ mJ ⟨hJ, vsJ, hcfgJ, hcvJ, hflJ, hxJ, hmJ⟩
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            have hIdx1 : BitVec.ofNat 32 idx + 1 =
                                                BitVec.ofNat 32 (idx + 1) := by
                                              apply BitVec.eq_of_toNat_eq
                                              simp [Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 32)]
                                            rw [hIdx1]
                                            exact hRec (hJ, vsJ, idx + 1) mJ
                                              (Nat.sub_lt_sub_left hIdxLt (Nat.lt_succ_self idx))
                                              ⟨hcfgJ, hcvJ, hflJ, Nat.succ_le_of_lt hIdxLt, hxJ⟩
                                              (by framecalc using hmJ)
                                      · intro _Js hJs
                                        exact vg_commit_inner_wp
                                          (stepOffAddr := stepOffAddr) (provenUnsat := provenUnsat)
                                          hAddU hHasB hAddB hHasTern hAddC
                                          hPop hw64 hcfgCur hcvCur hflCur hxCur hmCurF
                                          hTbl hIdxLt hJs hk
              · ftactic =>
                  exact vg_commit_tail_wp hProp hxCur hmCurF
                    fun r h' ext' vs' m' hm6' hc' hb' hl' hr hcl' hfl' h20 h1 h10 hm' =>
                      hk r h' ext' vs' m' hm6' (FullHdr.CfgEq.trans hcfgCur hc') hb' hl' hr hcl'
                        (Nat.le_trans hfl' hflCur) h20 h1 h10 hm'

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
