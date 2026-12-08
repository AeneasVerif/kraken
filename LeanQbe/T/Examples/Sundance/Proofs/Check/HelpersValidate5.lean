/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Check.Validate
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.HelperSpecs
public import LeanQbe.T.Examples.Sundance.Proofs.Lib.StateLens
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersValidate1
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersValidate2
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersValidate3
public import LeanQbe.T.Examples.Sundance.Proofs.Check.HelpersValidate4
public import LeanQbe.T.Examples.Sundance.Proofs.Check.WireView
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# FrameCalc WP Proofs: `sc_validate_prob`, `sc_validate_cert` & `validate_tableImpl`

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) the two top-level
validators in `Sundance/Check/Validate.lean` against their frozen contracts in
`Sundance.Spec.Check`:
- `sc_validate_prob` (`scValidateProbSpec`)
- `sc_validate_cert` (`scValidateCertSpec`)

and assembles the 19-function segment certificate `validate_tableImpl`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Sundance.Proofs.Check

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Sundance.Ref
open LeanQbe.T.Examples.Sundance.Spec
open LeanQbe.T.Examples.Sundance.Spec.Check
open LeanQbe.T.Examples.Sundance.Check
open LeanQbe.T.Examples.Sundance.Check.Validate
open LeanQbe.T.Examples.Sundance.Proofs.Lib
open scoped LeanQbe.T.FC

public section

private theorem u32_eq_of_bv64 {bs : List UInt8} {off : Nat} {v : UInt32}
    (h : rd32Bv64 bs off = BitVec.ofNat 64 v.toNat) : rd32Bs bs off = v := by
  have ht := congrArg BitVec.toNat h
  rw [rd32Bv64_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans (UInt32.toNat_lt_size v) (by decide))] at ht
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  exact ht

private theorem decodeDtCtorsAux_le (ws : Array UInt32) :
    ∀ k pos acc ctors pos', pos ≤ ws.size →
      decodeDtCtorsAux ws k pos acc = some (ctors, pos') → pos' ≤ ws.size
  | 0, _, _, _, _, hle, h => by unfold decodeDtCtorsAux at h; cases h; exact hle
  | k + 1, pos, acc, ctors, pos', _, h => by
      unfold decodeDtCtorsAux at h
      split at h
      · dsimp only at h
        cases hs : decodeSymSlice? ws (pos + 2) ws[pos + 1].toNat with
        | none => rw [hs] at h; cases h
        | some p =>
          rw [hs] at h
          unfold decodeSymSlice? at hs
          split at hs
          · cases hs; exact decodeDtCtorsAux_le ws k _ _ _ _ (by omega) h
          · cases hs
      · cases h

private theorem dtValidFrom_of_decodeDtTableAux (ws : Array UInt32) :
    ∀ fuel pos acc dts, pos ≤ ws.size →
      decodeDtTableAux ws fuel pos acc = some dts → DtValidFrom ws fuel pos
  | 0, pos, acc, dts, _, h => by
      unfold decodeDtTableAux at h
      by_cases heq : pos = ws.size
      · exact heq
      · simp [heq] at h
  | fuel + 1, pos, acc, dts, _, h => by
      unfold decodeDtTableAux at h
      by_cases heq : pos = ws.size
      · exact Or.inl heq
      · have hne : (pos == ws.size) = false := by simp [heq]
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i h1
          cases hc : decodeDtCtorsAux ws ws[pos + 1].toNat (pos + 2) [] with
          | none => rw [hc] at h; cases h
          | some p =>
            rw [hc] at h
            rcases p with ⟨ctors, pos'⟩
            dsimp only at h
            split at h
            · rename_i hlt
              have hpos' : pos' ≤ ws.size := decodeDtCtorsAux_le ws _ _ _ _ _ (by omega) hc
              have hget : ws.getD (pos + 1) 0 = ws[pos + 1] := by simp [h1]
              exact Or.inr ⟨by omega, pos', hlt, hpos', ⟨ctors, by rwa [hget]⟩,
                dtValidFrom_of_decodeDtTableAux ws fuel pos' _ dts hpos' h⟩
            · cases h
        · cases h

private theorem dtValidFrom_of_decodeDtTable? {ws : Array UInt32} {dts : Array DtDeclWire}
    (h : decodeDtTable? ws = some dts) : DtValidFrom ws ws.size 0 :=
  dtValidFrom_of_decodeDtTableAux ws ws.size 0 [] dts (Nat.zero_le _) h

private theorem probLayout_totalBytes_lt (ph : ProbHeader) : ph.layout.totalBytes < 2 ^ 64 := by
  have hlt : ∀ x : UInt32, x.toNat < 2 ^ 32 := UInt32.toNat_lt_size
  have := hlt ph.nSorts; have := hlt ph.nSyms; have := hlt ph.nNodes; have := hlt ph.nPool
  have := hlt ph.nLit; have := hlt ph.nAsserts; have := hlt ph.nLemmas; have := hlt ph.nDt
  dsimp only [ProbHeader.layout, probHeaderBytes, recordBytes]
  let x1 := Cpc.Wire.align8 (64 + ph.nSorts.toNat * 16)
  let x2 := Cpc.Wire.align8 (x1 + ph.nSyms.toNat * 16)
  let x3 := Cpc.Wire.align8 (x2 + ph.nNodes.toNat * 16)
  let x4 := Cpc.Wire.align8 (x3 + ph.nPool.toNat * 4)
  let x5 := Cpc.Wire.align8 (x4 + ph.nLit.toNat * 8)
  let x6 := Cpc.Wire.align8 (x5 + ph.nAsserts.toNat * 4)
  let x7 := Cpc.Wire.align8 (x6 + ph.nLemmas.toNat * 4)
  have := Cpc.Wire.align8_lt (64 + ph.nSorts.toNat * 16)
  have := Cpc.Wire.align8_lt (x1 + ph.nSyms.toNat * 16)
  have := Cpc.Wire.align8_lt (x2 + ph.nNodes.toNat * 16)
  have := Cpc.Wire.align8_lt (x3 + ph.nPool.toNat * 4)
  have := Cpc.Wire.align8_lt (x4 + ph.nLit.toNat * 8)
  have := Cpc.Wire.align8_lt (x5 + ph.nAsserts.toNat * 4)
  have := Cpc.Wire.align8_lt (x6 + ph.nLemmas.toNat * 4)
  have := Cpc.Wire.align8_lt (x7 + ph.nDt.toNat * 4)
  change Cpc.Wire.align8 (x7 + ph.nDt.toNat * 4) < 2 ^ 64
  omega

private theorem certLayout_totalBytes_lt (ch : CertHeader) : ch.layout.totalBytes < 2 ^ 64 := by
  have hlt : ∀ x : UInt32, x.toNat < 2 ^ 32 := UInt32.toNat_lt_size
  have := hlt ch.nSortsX; have := hlt ch.nSymsX; have := hlt ch.nNodesX; have := hlt ch.nPoolX
  have := hlt ch.nLitX; have := hlt ch.stepWords; have := hlt ch.auxBytes
  dsimp only [CertHeader.layout, certHeaderBytes, recordBytes]
  let x1 := Cpc.Wire.align8 (64 + ch.nSortsX.toNat * 16)
  let x2 := Cpc.Wire.align8 (x1 + ch.nSymsX.toNat * 16)
  let x3 := Cpc.Wire.align8 (x2 + ch.nNodesX.toNat * 16)
  let x4 := Cpc.Wire.align8 (x3 + ch.nPoolX.toNat * 4)
  let x5 := Cpc.Wire.align8 (x4 + ch.nLitX.toNat * 8)
  let x6 := Cpc.Wire.align8 (x5 + ch.stepWords.toNat * 4)
  have := Cpc.Wire.align8_lt (64 + ch.nSortsX.toNat * 16)
  have := Cpc.Wire.align8_lt (x1 + ch.nSymsX.toNat * 16)
  have := Cpc.Wire.align8_lt (x2 + ch.nNodesX.toNat * 16)
  have := Cpc.Wire.align8_lt (x3 + ch.nPoolX.toNat * 4)
  have := Cpc.Wire.align8_lt (x4 + ch.nLitX.toNat * 8)
  have := Cpc.Wire.align8_lt (x5 + ch.stepWords.toNat * 4)
  have := Cpc.Wire.align8_lt (x6 + ch.auxBytes.toNat)
  change Cpc.Wire.align8 (x6 + ch.auxBytes.toNat) < 2 ^ 64
  omega

private theorem probHdrFromBs_eq_of_decode {probBytes : List UInt8} {prob : SundanceProb}
    (hprob : decodeProbBytes? probBytes = some prob) : probHdrFromBs probBytes = prob.hdr := by
  have he := decodeProbBytes?_elim hprob
  obtain ⟨hdrWs, hhw, hhd⟩ := probHeader_ofWords?_of_bs probBytes he.2.2.2.1
  unfold decodeProbBytes? at hprob
  simp only [Option.bind_eq_bind, hhw, Option.bind_some, hhd] at hprob
  split at hprob; · cases hprob
  split at hprob; · cases hprob
  split at hprob; · cases hprob
  cases h1 : decodeSortRecs? probBytes (probHdrFromBs probBytes).layout.sortOff
      (probHdrFromBs probBytes).nSorts.toNat <;> rw [h1] at hprob
  · cases hprob
  simp only [Option.bind_some] at hprob
  cases h2 : decodeSymRecs? probBytes (probHdrFromBs probBytes).layout.symOff
      (probHdrFromBs probBytes).nSyms.toNat <;> rw [h2] at hprob
  · cases hprob
  simp only [Option.bind_some] at hprob
  cases h3 : decodeNodeRecs? probBytes (probHdrFromBs probBytes).layout.nodeOff
      (probHdrFromBs probBytes).nNodes.toNat <;> rw [h3] at hprob
  · cases hprob
  simp only [Option.bind_some] at hprob
  cases h4 : decodeU32Array? probBytes (probHdrFromBs probBytes).layout.poolOff
      (probHdrFromBs probBytes).nPool.toNat <;> rw [h4] at hprob
  · cases hprob
  simp only [Option.bind_some] at hprob
  cases h5 : decodeU64Array? probBytes (probHdrFromBs probBytes).layout.litOff
      (probHdrFromBs probBytes).nLit.toNat <;> rw [h5] at hprob
  · cases hprob
  simp only [Option.bind_some] at hprob
  cases h6 : decodeU32Array? probBytes (probHdrFromBs probBytes).layout.assertOff
      (probHdrFromBs probBytes).nAsserts.toNat <;> rw [h6] at hprob
  · cases hprob
  simp only [Option.bind_some] at hprob
  cases h7 : decodeU32Array? probBytes (probHdrFromBs probBytes).layout.lemmaOff
      (probHdrFromBs probBytes).nLemmas.toNat <;> rw [h7] at hprob
  · cases hprob
  simp only [Option.bind_some] at hprob
  cases h8 : decodeU32Array? probBytes (probHdrFromBs probBytes).layout.dtOff
      (probHdrFromBs probBytes).nDt.toNat <;> rw [h8] at hprob
  · cases hprob
  simp only [Option.bind_some] at hprob
  cases h9 : decodeDtTable? _ <;> rw [h9] at hprob
  · cases hprob
  simp only [Option.bind_some, Option.some.injEq] at hprob
  subst hprob; rfl

/-- `sc_validate_prob` satisfies the frozen `scValidateProbSpec`. -/
theorem sc_validate_prob_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hSorts : Γ.Has "sc_validate_sorts" scValidateSortsSpec)
    (hSyms : Γ.Has "sc_validate_syms" scValidateSymsSpec)
    (hNodes : Γ.Has "sc_validate_prob_nodes" scValidateProbNodesSpec)
    (hIds : Γ.Has "sc_validate_ids_lt" scValidateIdsLtSpec)
    (hDt : Γ.Has "sc_validate_dt" scValidateDtSpec) :
    ∀ xs m Q X, scValidateProbSpec xs m Q X →
      Func.wp Γ sc_validate_prob_body xs m Q X := by
  rintro ⟨statePtr, probPtr, probLen, ⟨⟩⟩ mem Q X
    ⟨st, probBytes, R, hlenEq, _hptrFit, hm, hQ⟩
  unfold Func.wp sc_validate_prob_body
  have hret0 : Q (0, ()) mem :=
    hQ 0#64 st mem (Or.inl rfl) hm (fun h => absurd h (by decide))
  sym =>
    fsteps_nogrp
    · tactic => exact hret0
    · tactic => exact hret0
    · ftactic =>
        have hlen64 : 64 ≤ probBytes.length := by bv_omega
        have hlen60 : probBytes.length < 2 ^ 60 := by bv_omega
        sym =>
          fcall hRd32
          fsteps_nogrp
          · tactic => exact hret0
          · fcall hRd32
            fsteps_nogrp
            · tactic => exact hret0
            · fcall hRd32
              fsteps_nogrp
              · tactic => exact hret0
              · fcall hRd32
                fsteps_nogrp
                · tactic => exact hret0
                · fcall hRd32
                  fsteps_nogrp
                  · tactic => exact hret0
                  · fcall hRd32
                    fsteps_nogrp
                    · tactic => exact hret0
                    · ftactic =>
                        have hmag : rd32Bs probBytes 0 = probMagic := by
                          apply u32_eq_of_bv64
                          have h1 : rd32Bv64 probBytes (0 : BitVec 64).toNat = 0x31435043 :=
                            by assumption
                          exact h1
                        have hver : rd32Bs probBytes 4 = formatVersion := by
                          apply u32_eq_of_bv64
                          have h1 : rd32Bv64 probBytes (4 : BitVec 64).toNat = 1 := by assumption
                          exact h1
                        have hres : rd32Bs probBytes 48 = 0 ∧ rd32Bs probBytes 52 = 0 ∧
                            rd32Bs probBytes 56 = 0 ∧ rd32Bs probBytes 60 = 0 := by
                          refine ⟨u32_eq_of_bv64 (by assumption), u32_eq_of_bv64 (by assumption),
                            u32_eq_of_bv64 (by assumption), u32_eq_of_bv64 (by assumption)⟩
                        sym =>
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
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          fsteps_nogrp
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · ftactic =>
                              let ph := probHdrFromBs probBytes
                              have hSortsLe : (rd32Bv64 probBytes (8 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hSymsLe : (rd32Bv64 probBytes (12 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hNodesLe : (rd32Bv64 probBytes (16 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hPoolLe : (rd32Bv64 probBytes (20 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hAssertsLe : (rd32Bv64 probBytes (28 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hLemmasLe : (rd32Bv64 probBytes (32 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hDtLe : (rd32Bv64 probBytes (36 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              generalize hg8 : rd32Bv64 probBytes (8 : BitVec 64).toNat = nSortsBv
                              generalize hg12 : rd32Bv64 probBytes (12 : BitVec 64).toNat = nSymsBv
                              generalize hg16 : rd32Bv64 probBytes (16 : BitVec 64).toNat = nNodesBv
                              generalize hg20 : rd32Bv64 probBytes (20 : BitVec 64).toNat = nPoolBv
                              generalize hg28 :
                                rd32Bv64 probBytes (28 : BitVec 64).toNat = nAssertsBv
                              generalize hg32 :
                                rd32Bv64 probBytes (32 : BitVec 64).toNat = nLemmasBv
                              generalize hg36 : rd32Bv64 probBytes (36 : BitVec 64).toNat = nDtBv
                              generalize hg40 : rd32Bv64 probBytes (40 : BitVec 64).toNat = pBytesBv
                              have h8e : nSortsBv.toNat = (rd32Bs probBytes 8).toNat := by
                                rw [← hg8, rd32Bv64_toNat]; rfl
                              have h12e : nSymsBv.toNat = (rd32Bs probBytes 12).toNat := by
                                rw [← hg12, rd32Bv64_toNat]; rfl
                              have h16e : nNodesBv.toNat = (rd32Bs probBytes 16).toNat := by
                                rw [← hg16, rd32Bv64_toNat]; rfl
                              have h20e : nPoolBv.toNat = (rd32Bs probBytes 20).toNat := by
                                rw [← hg20, rd32Bv64_toNat]; rfl
                              have h28e : nAssertsBv.toNat = (rd32Bs probBytes 28).toNat := by
                                rw [← hg28, rd32Bv64_toNat]; rfl
                              have h32e : nLemmasBv.toNat = (rd32Bs probBytes 32).toNat := by
                                rw [← hg32, rd32Bv64_toNat]; rfl
                              have h36e : nDtBv.toNat = (rd32Bs probBytes 36).toNat := by
                                rw [← hg36, rd32Bv64_toNat]; rfl
                              have h40e : pBytesBv.toNat = (rd32Bs probBytes 40).toNat := by
                                rw [← hg40, rd32Bv64_toNat]; rfl
                              rw [hg8] at hSortsLe; rw [hg12] at hSymsLe; rw [hg16] at hNodesLe
                              rw [hg20] at hPoolLe; rw [hg28] at hAssertsLe
                              rw [hg32] at hLemmasLe; rw [hg36] at hDtLe
                              clear hg8 hg12 hg16 hg20 hg28 hg32 hg36 hg40
                              sym =>
                                fcall hProbSec
                                fsteps_nogrp
                                · tactic => exact hret0
                                · tactic => exact hret0
                                · ftactic =>
                                    have htotMod : (BitVec.ofNat 64
                                        (probSecOff ph.layout (8 : BitVec 64).toNat)).toNat =
                                        ph.layout.totalBytes := by
                                      change (BitVec.ofNat 64 ph.layout.totalBytes).toNat = _
                                      have hle : ph.layout.totalBytes < 2 ^ 64 :=
                                        probLayout_totalBytes_lt ph
                                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hle]
                                    have hlenTot : probBytes.length = ph.layout.totalBytes := by
                                      have h1 : probLen = BitVec.ofNat 64
                                          (probSecOff ph.layout (8 : BitVec 64).toNat) :=
                                        by assumption
                                      have h2 := congrArg BitVec.toNat h1
                                      rw [hlenEq, htotMod] at h2; exact h2
                                    have hpbTot : (rd32Bs probBytes 40).toNat =
                                        ph.layout.totalBytes := by
                                      have h1 : pBytesBv = BitVec.ofNat 64
                                          (probSecOff ph.layout (8 : BitVec 64).toNat) :=
                                        by assumption
                                      have h2 := congrArg BitVec.toNat h1
                                      rw [h40e, htotMod] at h2; exact h2
                                    obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩ :=
                                      probLayout_bounds ph
                                    sym =>
                                      fcall hProbSec
                                      fsteps_nogrp
                                      fcall hProbSec
                                      fsteps_nogrp
                                      fcall hProbSec
                                      fsteps_nogrp
                                      fcall hProbSec
                                      fsteps_nogrp
                                      fcall hProbSec
                                      fsteps_nogrp
                                      fcall hProbSec
                                      fsteps_nogrp
                                      fcall hProbSec
                                      fsteps_nogrp
                                      ftactic =>
                                        have hso : (BitVec.ofNat 64 (probSecOff ph.layout
                                            (0 : BitVec 64).toNat)).toNat = ph.layout.sortOff := by
                                          change (BitVec.ofNat 64 ph.layout.sortOff).toNat = _
                                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                        have hsy : (BitVec.ofNat 64 (probSecOff ph.layout
                                            (1 : BitVec 64).toNat)).toNat = ph.layout.symOff := by
                                          change (BitVec.ofNat 64 ph.layout.symOff).toNat = _
                                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                        have hno : (BitVec.ofNat 64 (probSecOff ph.layout
                                            (2 : BitVec 64).toNat)).toNat = ph.layout.nodeOff := by
                                          change (BitVec.ofNat 64 ph.layout.nodeOff).toNat = _
                                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                        have hpo : (BitVec.ofNat 64 (probSecOff ph.layout
                                            (3 : BitVec 64).toNat)).toNat = ph.layout.poolOff := by
                                          change (BitVec.ofNat 64 ph.layout.poolOff).toNat = _
                                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                        have haso : (BitVec.ofNat 64 (probSecOff ph.layout
                                            (5 : BitVec 64).toNat)).toNat =
                                            ph.layout.assertOff := by
                                          change (BitVec.ofNat 64 ph.layout.assertOff).toNat = _
                                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                        have hleo : (BitVec.ofNat 64 (probSecOff ph.layout
                                            (6 : BitVec 64).toNat)).toNat = ph.layout.lemmaOff := by
                                          change (BitVec.ofNat 64 ph.layout.lemmaOff).toNat = _
                                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                        have hdto : (BitVec.ofNat 64 (probSecOff ph.layout
                                            (7 : BitVec 64).toNat)).toNat = ph.layout.dtOff := by
                                          change (BitVec.ofNat 64 ph.layout.dtOff).toNat = _
                                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                        generalize gs0 : BitVec.ofNat 64 (probSecOff ph.layout
                                            (0 : BitVec 64).toNat) = sortOff
                                        generalize gs1 : BitVec.ofNat 64 (probSecOff ph.layout
                                            (1 : BitVec 64).toNat) = symOff
                                        generalize gs2 : BitVec.ofNat 64 (probSecOff ph.layout
                                            (2 : BitVec 64).toNat) = nodeOff
                                        generalize gs3 : BitVec.ofNat 64 (probSecOff ph.layout
                                            (3 : BitVec 64).toNat) = poolOff
                                        generalize gs5 : BitVec.ofNat 64 (probSecOff ph.layout
                                            (5 : BitVec 64).toNat) = assertOff
                                        generalize gs6 : BitVec.ofNat 64 (probSecOff ph.layout
                                            (6 : BitVec 64).toNat) = lemmaOff
                                        generalize gs7 : BitVec.ofNat 64 (probSecOff ph.layout
                                            (7 : BitVec 64).toNat) = dtOff
                                        rw [gs0] at hso; rw [gs1] at hsy; rw [gs2] at hno
                                        rw [gs3] at hpo; rw [gs5] at haso; rw [gs6] at hleo
                                        rw [gs7] at hdto
                                        clear gs0 gs1 gs2 gs3 gs5 gs6 gs7
                                        have hph8 : ph.nSorts.toNat = nSortsBv.toNat := h8e.symm
                                        have hph12 : ph.nSyms.toNat = nSymsBv.toNat := h12e.symm
                                        have hph16 : ph.nNodes.toNat = nNodesBv.toNat := h16e.symm
                                        have hph20 : ph.nPool.toNat = nPoolBv.toNat := h20e.symm
                                        have hph28 : ph.nAsserts.toNat = nAssertsBv.toNat :=
                                          h28e.symm
                                        have hph32 : ph.nLemmas.toNat = nLemmasBv.toNat := h32e.symm
                                        have hph36 : ph.nDt.toNat = nDtBv.toNat := h36e.symm
                                        have hdtDec := decodeU32Array?_of_le probBytes
                                          dtOff.toNat nDtBv.toNat (by omega)
                                        sym =>
                                          fcall hSorts
                                          rename_i rcSo hSo01 hSoOk
                                          fsteps_nogrp
                                          · tactic => exact hret0
                                          · fcall hSyms
                                            rename_i rcSy hSy01 hSyOk
                                            fsteps_nogrp
                                            · tactic => exact hret0
                                            · fcall hNodes
                                              rename_i rcNo hNo01 hNoOk
                                              fsteps_nogrp
                                              · tactic => exact hret0
                                              · fcall hIds
                                                rename_i rcAs hAs01 hAsOk
                                                fsteps_nogrp
                                                · tactic => exact hret0
                                                · fcall hIds
                                                  rename_i rcLe hLe01 hLeOk
                                                  fsteps_nogrp
                                                  · tactic => exact hret0
                                                  · fcall hDt
                                                    rename_i rcDt hDt01 hDtOk
                                                    fsteps_nogrp
                                                    · tactic => exact hret0
                                                    · ftactic =>
                                                        have hSo1 : rcSo = 1#64 := by
                                                          rcases hSo01 with rfl | rfl
                                                          · exact absurd rfl (by assumption)
                                                          · rfl
                                                        have hSy1 : rcSy = 1#64 := by
                                                          rcases hSy01 with rfl | rfl
                                                          · exact absurd rfl (by assumption)
                                                          · rfl
                                                        have hNo1 : rcNo = 1#64 := by
                                                          rcases hNo01 with rfl | rfl
                                                          · exact absurd rfl (by assumption)
                                                          · rfl
                                                        have hAs1 : rcAs = 1#64 := by
                                                          rcases hAs01 with rfl | rfl
                                                          · exact absurd rfl (by assumption)
                                                          · rfl
                                                        have hLe1 : rcLe = 1#64 := by
                                                          rcases hLe01 with rfl | rfl
                                                          · exact absurd rfl (by assumption)
                                                          · rfl
                                                        have hDt1 : rcDt = 1#64 := by
                                                          rcases hDt01 with rfl | rfl
                                                          · exact absurd rfl (by assumption)
                                                          · rfl
                                                        have hSortsOk := hSoOk hSo1
                                                        have hSymsOk := hSyOk hSy1
                                                        have hNodesOk := hNoOk hNo1
                                                        have hAssertsOk := hAsOk hAs1
                                                        have hLemmasOk := hLeOk hLe1
                                                        obtain ⟨dts, hdts⟩ := hDtOk hDt1
                                                        have hdtVal : DtValidFrom
                                                            (((List.range
                                                              (rd32Bs probBytes 36).toNat).map
                                                              (fun i => rd32Bs probBytes
                                                                (ph.layout.dtOff + 4 * i))).toArray)
                                                            (rd32Bs probBytes 36).toNat 0 := by
                                                          have hvf :=
                                                            dtValidFrom_of_decodeDtTable? hdts
                                                          simpa [hdto, h36e] using hvf
                                                        obtain ⟨prob, hprobDec, hprobWf, hprobSz⟩ :=
                                                          decodeProbBytes?_of_checks hlen64 hmag
                                                            hver hres hpbTot hlenTot
                                                            (fun i hi => by
                                                              have h := hSortsOk i (by omega)
                                                              simpa [hso] using h)
                                                            (fun i hi => by
                                                              have h := hSymsOk i (by omega)
                                                              rw [hsy] at h
                                                              rwa [UInt32.toNat_toUInt8])
                                                            (by
                                                              simpa [hno, hpo, h8e, h16e, h20e]
                                                                using hNodesOk)
                                                            (fun i hi => by
                                                              have h := hAssertsOk i (by omega)
                                                              simpa [haso, h16e] using h)
                                                            (fun i hi => by
                                                              have h := hLemmasOk i (by omega)
                                                              simpa [hleo, h16e] using h)
                                                            hdtVal
                                                        rw [SundanceStateAt_eq_array64,
                                                          array64_eq_array] at hm
                                                        dsimp only [SundanceStateView.toWords64]
                                                          at hm
                                                        sym =>
                                                          fsteps
                                                          tactic =>
                                                            let st' : SundanceStateView :=
                                                              { st with
                                                                probPtr := probPtr
                                                                probLen := probLen
                                                                nProbNodes := nNodesBv }
                                                            refine hQ 1#64 st' _ (Or.inr rfl) ?_
                                                              (fun _ => ⟨prob, hprobDec, hprobWf,
                                                                rfl, rfl, by
                                                                  change
                                                                    nNodesBv.toNat =
                                                                      prob.nodes.size
                                                                  omega⟩)
                                                            rw [SundanceStateAt_eq_array64]
                                                            dsimp only [SundanceStateView.toWords64,
                                                              st']
                                                            framecalc

private def CertPnIf (probBytes certBytes : List UInt8) (prob : SundanceProb) : Prop :=
  0 < (rd32Bs certBytes 20).toNat →
    ProbNodesWireValid probBytes prob.hdr.layout.nodeOff prob.hdr.layout.poolOff
      prob.sorts.size prob.nodes.size prob.pool.size

/-- `sc_validate_cert` satisfies the frozen `scValidateCertSpec`. -/
theorem sc_validate_cert_wp (Γ : Env)
    (hRd32 : Γ.Has "sc_rd32" scRd32Spec)
    (hProbSec : Γ.Has "sc_prob_section_off" scProbSectionOffSpec)
    (hCertSec : Γ.Has "sc_cert_section_off" scCertSectionOffSpec)
    (hSorts : Γ.Has "sc_validate_sorts" scValidateSortsSpec)
    (hSyms : Γ.Has "sc_validate_syms" scValidateSymsSpec)
    (hPNodes : Γ.Has "sc_validate_prob_nodes" scValidateProbNodesSpec)
    (hCNodes : Γ.Has "sc_validate_cert_nodes" scValidateCertNodesSpec)
    (hSteps : Γ.Has "sc_validate_steps" scValidateStepsSpec) :
    ∀ xs m Q X, scValidateCertSpec xs m Q X →
      Func.wp Γ sc_validate_cert_body xs m Q X := by
  rintro ⟨statePtr, certPtr, certLen, ⟨⟩⟩ mem Q X
    ⟨st, prob, probBytes, certBytes, R, hprob, hprobWf, hlenEq, _hptrFit, hm, hQ⟩
  unfold Func.wp sc_validate_cert_body
  have hret0 : Q (0, ()) mem :=
    hQ 0#64 st mem (Or.inl rfl) hm (fun h => absurd h (by decide))
  have hpE := decodeProbBytes?_elim hprob
  have hp64 : 64 ≤ probBytes.length := hpE.2.2.2.1
  have hp60 : probBytes.length < 2 ^ 60 := by
    have hlt : prob.hdr.probBytes.toNat < 2 ^ 32 := UInt32.toNat_lt_size prob.hdr.probBytes
    have heq := hpE.2.1; omega
  have hphEq : probHdrFromBs probBytes = prob.hdr := probHdrFromBs_eq_of_decode hprob
  sym =>
    fsteps_nogrp
    · tactic => exact hret0
    · tactic => exact hret0
    · ftactic =>
        have hc64 : 64 ≤ certBytes.length := by bv_omega
        have hc60 : certBytes.length < 2 ^ 60 := by bv_omega
        sym =>
          fcall hRd32
          fsteps_nogrp
          · tactic => exact hret0
          · fcall hRd32
            fsteps_nogrp
            · tactic => exact hret0
            · fcall hRd32
              fsteps_nogrp
              · tactic => exact hret0
              · fcall hRd32
                fsteps_nogrp
                · tactic => exact hret0
                · fcall hRd32
                  fsteps_nogrp
                  · tactic => exact hret0
                  · fcall hRd32
                    fsteps_nogrp
                    · tactic => exact hret0
                    · ftactic =>
                        have hmag : rd32Bs certBytes 0 = certMagic :=
                          u32_eq_of_bv64 (by assumption)
                        have hver : rd32Bs certBytes 4 = formatVersion :=
                          u32_eq_of_bv64 (by assumption)
                        have hres : rd32Bs certBytes 48 = 0 ∧ rd32Bs certBytes 52 = 0 ∧
                            rd32Bs certBytes 56 = 0 ∧ rd32Bs certBytes 60 = 0 :=
                          ⟨u32_eq_of_bv64 (by assumption), u32_eq_of_bv64 (by assumption),
                           u32_eq_of_bv64 (by assumption), u32_eq_of_bv64 (by assumption)⟩
                        sym =>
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
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          fsteps_nogrp
                          fcall hRd32
                          fsteps_nogrp
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · tactic => exact hret0
                          · ftactic =>
                              let ch := certHdrFromBs certBytes
                              have hSxLe : (rd32Bv64 certBytes (8 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hYmxLe : (rd32Bv64 certBytes (12 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hNxLe : (rd32Bv64 certBytes (16 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hPxLe : (rd32Bv64 certBytes (20 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hStepsLe : (rd32Bv64 certBytes (28 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              have hSwLe : (rd32Bv64 certBytes (32 : BitVec 64).toNat).toNat ≤
                                  0x4000000 := by bv_omega
                              generalize hg8 : rd32Bv64 certBytes (8 : BitVec 64).toNat = nSxBv
                              generalize hg12 : rd32Bv64 certBytes (12 : BitVec 64).toNat = nYmxBv
                              generalize hg16 : rd32Bv64 certBytes (16 : BitVec 64).toNat = nNxBv
                              generalize hg20 : rd32Bv64 certBytes (20 : BitVec 64).toNat = nPxBv
                              generalize hg28 : rd32Bv64 certBytes (28 : BitVec 64).toNat = nStepsBv
                              generalize hg32 : rd32Bv64 certBytes (32 : BitVec 64).toNat = swBv
                              generalize hg36 : rd32Bv64 certBytes (36 : BitVec 64).toNat = mdBv
                              have h8e : nSxBv.toNat = (rd32Bs certBytes 8).toNat := by
                                rw [← hg8, rd32Bv64_toNat]; rfl
                              have h12e : nYmxBv.toNat = (rd32Bs certBytes 12).toNat := by
                                rw [← hg12, rd32Bv64_toNat]; rfl
                              have h16e : nNxBv.toNat = (rd32Bs certBytes 16).toNat := by
                                rw [← hg16, rd32Bv64_toNat]; rfl
                              have h20e : nPxBv.toNat = (rd32Bs certBytes 20).toNat := by
                                rw [← hg20, rd32Bv64_toNat]; rfl
                              have h28e : nStepsBv.toNat = (rd32Bs certBytes 28).toNat := by
                                rw [← hg28, rd32Bv64_toNat]; rfl
                              have h32e : swBv.toNat = (rd32Bs certBytes 32).toNat := by
                                rw [← hg32, rd32Bv64_toNat]; rfl
                              rw [hg8] at hSxLe; rw [hg12] at hYmxLe; rw [hg16] at hNxLe
                              rw [hg20] at hPxLe; rw [hg28] at hStepsLe; rw [hg32] at hSwLe
                              clear hg8 hg12 hg16 hg20 hg28 hg32 hg36
                              sym =>
                                fcall hCertSec
                                fsteps_nogrp
                                · tactic => exact hret0
                                · ftactic =>
                                    have htotMod : (BitVec.ofNat 64
                                        (certSecOff ch.layout (7 : BitVec 64).toNat)).toNat =
                                        ch.layout.totalBytes := by
                                      change (BitVec.ofNat 64 ch.layout.totalBytes).toNat = _
                                      have hle : ch.layout.totalBytes < 2 ^ 64 :=
                                        certLayout_totalBytes_lt ch
                                      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hle]
                                    have hlenTot : certBytes.length = ch.layout.totalBytes := by
                                      have h1 : certLen = BitVec.ofNat 64
                                          (certSecOff ch.layout (7 : BitVec 64).toNat) :=
                                        by assumption
                                      have h2 := congrArg BitVec.toNat h1
                                      rw [hlenEq, htotMod] at h2; exact h2
                                    obtain ⟨cb0, cb1, cb2, cb3, cb4, cb5, cb6, cb7⟩ :=
                                      certLayout_bounds ch
                                    have hm0 : (cell64 statePtr st.probPtr ⋆
                                        array64 (statePtr + 8) st.toWords64.tail ⋆
                                        bytes st.probPtr probBytes ⋆ bytes certPtr certBytes ⋆
                                        R) mem := by
                                      rw [SundanceStateAt_eq_array64,
                                        show st.toWords64 = st.probPtr :: st.toWords64.tail from
                                          rfl,
                                        array64_cons] at hm
                                      framecalc using hm
                                    clear hm
                                    sym =>
                                      fsteps_nogrp
                                      fcall hRd32
                                      fsteps_nogrp
                                      fcall hRd32
                                      fsteps_nogrp
                                      fcall hRd32
                                      fsteps_nogrp
                                      · tactic => exact hret0
                                      · tactic => exact hret0
                                      · tactic => exact hret0
                                      · ftactic =>
                                          have hpsLe : (rd32Bv64 probBytes
                                              (8 : BitVec 64).toNat).toNat ≤ 0x4000000 := by
                                            bv_omega
                                          have hpnLe : (rd32Bv64 probBytes
                                              (16 : BitVec 64).toNat).toNat ≤ 0x4000000 := by
                                            bv_omega
                                          have hppLe : (rd32Bv64 probBytes
                                              (20 : BitVec 64).toNat).toNat ≤ 0x4000000 := by
                                            bv_omega
                                          generalize gp8 : rd32Bv64 probBytes
                                            (8 : BitVec 64).toNat = nPsortsBv
                                          generalize gp16 : rd32Bv64 probBytes
                                            (16 : BitVec 64).toNat = nPnodesBv
                                          generalize gp20 : rd32Bv64 probBytes
                                            (20 : BitVec 64).toNat = nPpoolBv
                                          have hp8e : nPsortsBv.toNat = prob.sorts.size := by
                                            rw [← gp8, rd32Bv64_toNat,
                                              show (8 : BitVec 64).toNat = 8 from rfl,
                                              hpE.2.2.2.2.1, hpE.2.2.2.2.2.2.2.2.2.2.2.2.1]
                                          have hp16e : nPnodesBv.toNat = prob.nodes.size := by
                                            rw [← gp16, rd32Bv64_toNat,
                                              show (16 : BitVec 64).toNat = 16 from rfl,
                                              hpE.2.2.2.2.2.2.1, hpE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
                                          have hp20e : nPpoolBv.toNat = prob.pool.size := by
                                            rw [← gp20, rd32Bv64_toNat,
                                              show (20 : BitVec 64).toNat = 20 from rfl,
                                              hpE.2.2.2.2.2.2.2.1,
                                              hpE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
                                          rw [gp8] at hpsLe; rw [gp16] at hpnLe; rw [gp20] at hppLe
                                          clear gp8 gp16 gp20
                                          sym =>
                                            fcall hCertSec
                                            fsteps_nogrp
                                            fcall hCertSec
                                            fsteps_nogrp
                                            fcall hCertSec
                                            fsteps_nogrp
                                            ftactic =>
                                              have hsxo : (BitVec.ofNat 64 (certSecOff ch.layout
                                                  (0 : BitVec 64).toNat)).toNat =
                                                  ch.layout.sortXOff := by
                                                change
                                                  (BitVec.ofNat 64 ch.layout.sortXOff).toNat = _
                                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                              have hymxo : (BitVec.ofNat 64 (certSecOff ch.layout
                                                  (1 : BitVec 64).toNat)).toNat =
                                                  ch.layout.symXOff := by
                                                change (BitVec.ofNat 64 ch.layout.symXOff).toNat = _
                                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                              have hsto : (BitVec.ofNat 64 (certSecOff ch.layout
                                                  (5 : BitVec 64).toNat)).toNat =
                                                  ch.layout.stepOff := by
                                                change (BitVec.ofNat 64 ch.layout.stepOff).toNat = _
                                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                                              generalize gc0 : BitVec.ofNat 64 (certSecOff ch.layout
                                                (0 : BitVec 64).toNat) = sxOff
                                              generalize gc1 : BitVec.ofNat 64 (certSecOff ch.layout
                                                (1 : BitVec 64).toNat) = ymxOff
                                              generalize gc5 : BitVec.ofNat 64 (certSecOff ch.layout
                                                (5 : BitVec 64).toNat) = stepOff
                                              rw [gc0] at hsxo; rw [gc1] at hymxo; rw [gc5] at hsto
                                              clear gc0 gc1 gc5
                                              have hch8 : ch.nSortsX.toNat = nSxBv.toNat :=
                                                h8e.symm
                                              have hch12 : ch.nSymsX.toNat = nYmxBv.toNat :=
                                                h12e.symm
                                              have hch16 : ch.nNodesX.toNat = nNxBv.toNat :=
                                                h16e.symm
                                              have hch20 : ch.nPoolX.toNat = nPxBv.toNat :=
                                                h20e.symm
                                              have hch32 : ch.stepWords.toNat = swBv.toNat :=
                                                h32e.symm
                                              sym =>
                                                fcall hSorts
                                                rename_i rcSx hSx01 hSxOk
                                                fsteps_nogrp
                                                · tactic => exact hret0
                                                · fcall hSyms
                                                  rename_i rcYm hYm01 hYmOk
                                                  fsteps_nogrp
                                                  · tactic => exact hret0
                                                  · ftactic =>
                                                      have hSx1 : rcSx = 1#64 := by
                                                        rcases hSx01 with rfl | rfl
                                                        · exact absurd rfl (by assumption)
                                                        · rfl
                                                      have hYm1 : rcYm = 1#64 := by
                                                        rcases hYm01 with rfl | rfl
                                                        · exact absurd rfl (by assumption)
                                                        · rfl
                                                      have hSortsXOk := hSxOk hSx1
                                                      have hSymsXOk := hYmOk hYm1
                                                      have hpE1 :=
                                                        hpE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                                                      have hpbNo := (decodeNodeRecs?_elim
                                                        hpE1.2.2.1).1
                                                      have hpbPo := (decodeU32Array?_elim
                                                        hpE1.2.2.2.1).1
                                                      have hnnEq : prob.hdr.nNodes.toNat =
                                                          prob.nodes.size :=
                                                        hpE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
                                                      have hnpEq : prob.hdr.nPool.toNat =
                                                          prob.pool.size :=
                                                        hpE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
                                                      refine wp_join_grp_mem
                                                        (fun _ => CertPnIf probBytes certBytes prob)
                                                        (fun _ hpnIf => ?_)
                                                        (fun Jp hJp => ?_)
                                                      · have hstepDec := decodeU32Array?_of_le
                                                          certBytes stepOff.toNat swBv.toNat
                                                          (by omega)
                                                        sym =>
                                                          fsteps_nogrp
                                                          fcall hCNodes
                                                          rename_i rcCn hCn01 hCnOk
                                                          fsteps_nogrp
                                                          · tactic => exact hret0
                                                          · fcall hSteps
                                                            rename_i rcSt hSt01 hStOk
                                                            fsteps_nogrp
                                                            · tactic => exact hret0
                                                            · ftactic =>
                                                                have hCn1 : rcCn = 1#64 := by
                                                                  rcases hCn01 with rfl | rfl
                                                                  · exact absurd rfl (by assumption)
                                                                  · rfl
                                                                have hSt1 : rcSt = 1#64 := by
                                                                  rcases hSt01 with rfl | rfl
                                                                  · exact absurd rfl (by assumption)
                                                                  · rfl
                                                                have hCNodesOk := hCnOk hCn1
                                                                have hStepsOk := hStOk hSt1
                                                                have htotS :
                                                                    (nPsortsBv + nSxBv).toNat =
                                                                    prob.sorts.size +
                                                                      (rd32Bs certBytes 8).toNat :=
                                                                  by bv_omega
                                                                have htotN :
                                                                    (nPnodesBv + nNxBv).toNat =
                                                                    prob.nodes.size +
                                                                      (rd32Bs certBytes 16).toNat :=
                                                                  by bv_omega
                                                                obtain ⟨cert, hcertDec, hcertWf,
                                                                    hcertSz⟩ :=
                                                                  decodeCertBytes?_of_checks hprob
                                                                    hprobWf hc64 hmag hver hres
                                                                    hlenTot
                                                                    (fun i hi => by
                                                                      have h :=
                                                                        hSortsXOk i (by omega)
                                                                      simpa [hsxo, hp8e] using h)
                                                                    (fun i hi => by
                                                                      have h :=
                                                                        hSymsXOk i (by omega)
                                                                      rw [hymxo] at h
                                                                      rwa [UInt32.toNat_toUInt8])
                                                                    hpnIf
                                                                    (by
                                                                      rw [hphEq, hp16e, hp20e,
                                                                        htotS] at hCNodesOk
                                                                      exact hCNodesOk)
                                                                    (by simpa [hsto, h32e, h28e,
                                                                      htotN] using hStepsOk)
                                                                dsimp only
                                                                  [SundanceStateView.toWords64,
                                                                   List.tail] at hm0
                                                                sym =>
                                                                  fsteps
                                                                  tactic =>
                                                                    let st' : SundanceStateView :=
                                                                      { st with
                                                                        certPtr := certPtr
                                                                        certLen := certLen
                                                                        nCertNodes := nNxBv
                                                                        nSteps := nStepsBv
                                                                        maxDepth := mdBv }
                                                                    refine hQ 1#64 st' _
                                                                      (Or.inr rfl)
                                                                      ?_ (fun _ => ⟨cert, hcertDec,
                                                                        hcertWf, rfl, rfl, by
                                                                          change nStepsBv.toNat =
                                                                            cert.steps.size
                                                                          omega⟩)
                                                                    rw [SundanceStateAt_eq_array64]
                                                                    dsimp only
                                                                      [SundanceStateView.toWords64,
                                                                       st']
                                                                    framecalc
                                                      · sym =>
                                                          fsteps_nogrp
                                                          · fcall hProbSec
                                                            fsteps_nogrp
                                                            fcall hProbSec
                                                            fsteps_nogrp
                                                            ftactic =>
                                                              have hpno : (BitVec.ofNat 64
                                                                  (probSecOff
                                                                    (probHdrFromBs probBytes).layout
                                                                    (2 : BitVec 64).toNat)).toNat =
                                                                  prob.hdr.layout.nodeOff := by
                                                                rw [hphEq]
                                                                change (BitVec.ofNat 64
                                                                  prob.hdr.layout.nodeOff).toNat = _
                                                                rw [BitVec.toNat_ofNat,
                                                                  Nat.mod_eq_of_lt (by omega)]
                                                              have hppo : (BitVec.ofNat 64
                                                                  (probSecOff
                                                                    (probHdrFromBs probBytes).layout
                                                                    (3 : BitVec 64).toNat)).toNat =
                                                                  prob.hdr.layout.poolOff := by
                                                                rw [hphEq]
                                                                change (BitVec.ofNat 64
                                                                  prob.hdr.layout.poolOff).toNat = _
                                                                rw [BitVec.toNat_ofNat,
                                                                  Nat.mod_eq_of_lt (by omega)]
                                                              generalize gpn : BitVec.ofNat 64
                                                                (probSecOff
                                                                  (probHdrFromBs probBytes).layout
                                                                  (2 : BitVec 64).toNat) = pnOff
                                                              generalize gpp : BitVec.ofNat 64
                                                                (probSecOff
                                                                  (probHdrFromBs probBytes).layout
                                                                  (3 : BitVec 64).toNat) = ppOff
                                                              rw [gpn] at hpno; rw [gpp] at hppo
                                                              clear gpn gpp
                                                              sym =>
                                                                fcall hPNodes
                                                                rename_i rcPn hPn01 hPnOk
                                                                fsteps_nogrp
                                                                · tactic => exact hret0
                                                                · tactic =>
                                                                    have hPn1 : rcPn = 1#64 := by
                                                                      rcases hPn01 with rfl | rfl
                                                                      · exact absurd rfl
                                                                          (by assumption)
                                                                      · rfl
                                                                    intro _
                                                                    have h := hPnOk hPn1
                                                                    rw [hpno, hppo, hp8e, hp16e,
                                                                      hp20e] at h
                                                                    exact h
                                                          · tactic =>
                                                              intro hpos
                                                              have h0 : nPxBv.toNat = 0 := by
                                                                bv_omega
                                                              omega

/-- Segment certificate for all `19` functions in `Sundance/Check/Validate.lean`. -/
theorem validate_tableImpl (Γ : Env) (hSat : Γ.Sat validateSpecs) :
    TableImpl Γ Validate.fns validateSpecs := by
  have hAlign8 := has_sc_align8 hSat
  have hRd32 := has_sc_rd32 hSat
  have hNodeOp := has_sc_is_valid_node_op hSat
  have hStepOp := has_sc_is_valid_step_op hSat
  have hProbSec := has_sc_prob_section_off hSat
  have hCertSec := has_sc_cert_section_off hSat
  have hSorts := has_sc_validate_sorts hSat
  have hSyms := has_sc_validate_syms hSat
  have hIds := has_sc_validate_ids_lt hSat
  have hPNodes := has_sc_validate_prob_nodes hSat
  have hDt := has_sc_validate_dt hSat
  have hCNodes := has_sc_validate_cert_nodes hSat
  have hSteps := has_sc_validate_steps hSat
  have hOne := has_sc_check_node_typed_one hSat
  dsimp only [TableImpl, Validate.fns, validateSpecs]
  exact
    ⟨⟨⟨rfl, rfl, rfl⟩, sc_align8_wp Γ⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_rd32_wp Γ⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_rd64_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_is_valid_node_op_wp Γ⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_is_valid_step_op_wp Γ⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_prob_section_off_wp Γ hAlign8 hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_cert_section_off_wp Γ hAlign8 hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_find_step_off_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_validate_sorts_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_validate_syms_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_validate_ids_lt_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_validate_prob_nodes_wp Γ hRd32 hNodeOp hIds⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_validate_dt_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_validate_cert_nodes_wp Γ hRd32 hNodeOp hProbSec hCertSec⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_validate_steps_wp Γ hRd32 hStepOp hIds⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_node_typed_one_wp Γ hRd32⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_check_prob_typed_wp Γ hRd32 hProbSec hOne⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_validate_prob_wp Γ hRd32 hProbSec hSorts hSyms hPNodes hIds hDt⟩,
     ⟨⟨rfl, rfl, rfl⟩, sc_validate_cert_wp Γ hRd32 hProbSec hCertSec hSorts hSyms hPNodes hCNodes
       hSteps⟩,
     trivial⟩

end

end LeanQbe.T.Examples.Sundance.Proofs.Check
