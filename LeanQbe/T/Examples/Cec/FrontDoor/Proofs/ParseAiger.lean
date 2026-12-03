/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Src.ParseAiger
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Header
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proofs for AIGER Parsing & Remapping (`Cec/FrontDoor/Proofs/ParseAiger.lean`)

Proves `fd_parse_aig_hdr_wp`, `fd_remap_gold_lit_wp`, `fd_remap_impl_lit_wp`,
`fd_parse_latches_wp`, `fd_parse_outs_wp`, and `fd_emit_ands_wp`
(`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.FrontDoor.Proofs

open LeanQbe.T
open LeanQbe.T.ProofKit
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Src
open LeanQbe.T.Examples.Cec.FrontDoor.Src.ParseAiger
open LeanQbe.T.Examples.Cec.FrontDoor.Spec

private theorem u32_ofBV_toNat (x : BitVec 32) : (UInt32.ofBitVec x).toNat = x.toNat := rfl

private theorem bv_xor_u32 (a : UInt32) (l : BitVec 32) :
    (a ^^^ (UInt32.ofBitVec l &&& 1)).toBitVec = a.toBitVec ^^^ (l &&& 1) := by
  simp [UInt32.toBitVec_xor, UInt32.toBitVec_and]

private theorem fdPiValList_length (rm : RMap) (I0 : Nat) :
    (fdPiValList rm I0).length = I0 := by
  simp [fdPiValList]

private theorem fdPiValList_get (rm : RMap) (I0 i : Nat) (hi : i < I0) :
    (fdPiValList rm I0)[i]'(by simp [fdPiValList, hi]) =
      match piConstLookup rm.piConsts i with
      | some true => 1#32
      | some false => 0#32
      | none => fdNone32 := by
  simp only [fdPiValList, List.getElem_ofFn]; rfl

private theorem fdRemap1LatchList_length (I0 L0 : Nat) (rm : RMap) :
    (fdRemap1LatchList I0 L0 rm).length = rm.entries.size := by
  simp [fdRemap1LatchList]

private theorem fdRemap1LatchList_get (I0 L0 : Nat) (rm : RMap) (i : Nat)
    (hi : i < rm.entries.size) :
    (fdRemap1LatchList I0 L0 rm)[i]'(by simp [fdRemap1LatchList, hi]) =
      match rm.entries[i] with
      | .goldBit idx inv =>
        (UInt32.ofNat (2 * (I0 + 1 + idx)) ^^^ (if inv then 1 else 0)).toBitVec
      | .constVal true => 1#32
      | .constVal false => 0#32
      | .free => (UInt32.ofNat (2 * (I0 + L0 + 1 + countFreeBefore rm.entries i))).toBitVec := by
  simp only [fdRemap1LatchList, List.getElem_ofFn]; rfl

private theorem u32_ofNat_bv_eq (x : BitVec 32) (n : Nat) (_hn : n < 2 ^ 32) (h : x.toNat = n) :
    x = (UInt32.ofNat n).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simpa [UInt32.toNat_ofNat', Nat.mod_eq_of_lt _hn] using h

private theorem aig_hdr_check_iff (M I L A : BitVec 32) :
    (¬ 0x03FFFFFE#32 < M ∧
      BitVec.setWidth 64 M =
        BitVec.setWidth 64 I + BitVec.setWidth 64 L + BitVec.setWidth 64 A) ↔
      (M.toNat ≤ aigerMaxM ∧ M.toNat = I.toNat + L.toNat + A.toNat) := by
  have hM : M.toNat < 2 ^ 32 := M.isLt
  have hI : I.toNat < 2 ^ 32 := I.isLt
  have hL : L.toNat < 2 ^ 32 := L.isLt
  have hA : A.toNat < 2 ^ 32 := A.isLt
  have hMax : (0x03FFFFFE#32 : BitVec 32).toNat = aigerMaxM := rfl
  constructor
  · rintro ⟨h1, h2⟩
    have hle : M.toNat ≤ aigerMaxM := by
      rw [← hMax]; exact Nat.le_of_not_lt (by simpa [BitVec.lt_def] using h1)
    have h2n := congrArg BitVec.toNat h2
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : M.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : I.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : L.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : A.toNat < 2 ^ 64)] at h2n
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2n
    exact ⟨hle, h2n⟩
  · rintro ⟨hle, heq⟩
    refine ⟨?_, ?_⟩
    · intro hlt; rw [BitVec.lt_def, hMax] at hlt; omega
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by omega : M.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : I.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : L.toNat < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : A.toNat < 2 ^ 64)]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact heq

/-- WP soundness proof for `fd_parse_aig_hdr` against `fdParseAigHdrSpec`. -/
public theorem fd_parse_aig_hdr_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, fdParseAigHdrSpec xs m Q X → Func.wp Γ fd_parse_aig_hdr_body xs m Q X := by
  rintro ⟨cx, isImpl, ⟨⟩⟩ m Q X ⟨s, bs, R, hLen, hNoWrap, hm, hQ⟩
  let bufPtr := if isImpl == 0#32 then s.aig0_ptr else s.aig1_ptr
  let bufLen := if isImpl == 0#32 then s.aig0_len else s.aig1_len
  have hTake : bs.take bufLen.toNat = bs := by rw [hLen, List.take_length]
  rw [fdCtxMem_eq_At] at hm
  sym =>
    tactic =>
      refine wp_join_group (ts := [i64])
        (fun (b, ()) m' => b = bufPtr ∧ (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bs ⋆ R) m')
        ?_ ?_
      · rintro _ ⟨b, ⟨⟩⟩ m1 ⟨hb, hm1⟩; subst b
        sym =>
          tactic =>
            refine wp_join_group (ts := [i64])
              (fun (n, ()) m' =>
                n = bufLen ∧ (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bs ⋆ R) m')
              ?_ ?_
            · rintro _ ⟨n, ⟨⟩⟩ m2 ⟨hn, hm2⟩; subst n
              sym =>
                fsteps_nogrp
                fcall hPch; fsteps_nogrp
                fcall hPch; fsteps_nogrp
                fcall hPch; fsteps_nogrp
                fcall hPch; fsteps_nogrp
                fcall hPnum; fsteps_nogrp
                fcall hPch; fsteps_nogrp
                fcall hPnum; fsteps_nogrp
                fcall hPch; fsteps_nogrp
                fcall hPnum; fsteps_nogrp
                fcall hPch; fsteps_nogrp
                fcall hPnum; fsteps_nogrp
                fcall hPch; fsteps_nogrp
                fcall hPnum; fsteps_nogrp
                fcall hPch; fsteps_nogrp
                · ftactic =>
                    apply hQ false s _ (fun h => by cases h)
                    rw [fdCtxMem_eq_At]; framecalc
                · ftactic =>
                    apply hQ false s _ (fun h => by cases h)
                    rw [fdCtxMem_eq_At]; framecalc
                · ftactic =>
                    rename_i ok0 p0 h0T h0F hk0 ok1 p1 h1T h1F hk1 ok2 p2 h2T h2F hk2
                      ok3 p3 h3T h3F hk3 okM pM vM hMT hMF hkM ok4 p4 h4T h4F hk4
                      okI pI vI hIT hIF hkI ok5 p5 h5T h5F hk5 okL pL vL hLT hLF hkL
                      ok6 p6 h6T h6F hk6 okO pO vO hOT hOF hkO ok7 p7 h7T h7F hk7
                      okA pA vA hAT hAF hkA ok8 p8 h8T h8F hk8 hNotMax
                    have hHdr : parseAigerHdr bs =
                        some ({ M := vM.toNat, I := vI.toNat, L := vL.toNat,
                                O := vO.toNat, A := vA.toNat }, p8.toNat) := by
                      have ⟨hLe, hSum⟩ := (aig_hdr_check_iff vM vI vL vA).mp ⟨hNotMax, hc⟩
                      have hp0 : parseCh bs 0 97 = some p0.toNat := by
                        simpa [hTake] using h0T hk0
                      have hp1 : parseCh bs p0.toNat 105 = some p1.toNat := by
                        simpa [hTake] using h1T hk1
                      have hp2 : parseCh bs p1.toNat 103 = some p2.toNat := by
                        simpa [hTake] using h2T hk2
                      have hp3 : parseCh bs p2.toNat 32 = some p3.toNat := by
                        simpa [hTake] using h3T hk3
                      have hpM : parseDec bs p3.toNat = some (UInt32.ofBitVec vM, pM.toNat) := by
                        simpa [hTake] using hMT hkM
                      have hp4 : parseCh bs pM.toNat 32 = some p4.toNat := by
                        simpa [hTake] using h4T hk4
                      have hpI : parseDec bs p4.toNat = some (UInt32.ofBitVec vI, pI.toNat) := by
                        simpa [hTake] using hIT hkI
                      have hp5 : parseCh bs pI.toNat 32 = some p5.toNat := by
                        simpa [hTake] using h5T hk5
                      have hpL : parseDec bs p5.toNat = some (UInt32.ofBitVec vL, pL.toNat) := by
                        simpa [hTake] using hLT hkL
                      have hp6 : parseCh bs pL.toNat 32 = some p6.toNat := by
                        simpa [hTake] using h6T hk6
                      have hpO : parseDec bs p6.toNat = some (UInt32.ofBitVec vO, pO.toNat) := by
                        simpa [hTake] using hOT hkO
                      have hp7 : parseCh bs pO.toNat 32 = some p7.toNat := by
                        simpa [hTake] using h7T hk7
                      have hpA : parseDec bs p7.toNat = some (UInt32.ofBitVec vA, pA.toNat) := by
                        simpa [hTake] using hAT hkA
                      have hp8 : parseCh bs pA.toNat 10 = some p8.toNat := by
                        simpa [hTake] using h8T hk8
                      have hLe' : vI.toNat + vL.toNat + vA.toNat ≤ aigerMaxM := hSum ▸ hLe
                      simp [parseAigerHdr, hp0, hp1, hp2, hp3, hpM, hp4, hpI, hp5, hpL,
                        hp6, hpO, hp7, hpA, hp8, hLe', hSum]
                    let hdr : AigerHdr := ⟨vM.toNat, vI.toNat, vL.toNat, vO.toNat, vA.toNat⟩
                    let s' := if isImpl == 0#32 then
                        { s with M0 := BitVec.ofNat 32 hdr.M, I0 := BitVec.ofNat 32 hdr.I,
                                 L0 := BitVec.ofNat 32 hdr.L, O0 := BitVec.ofNat 32 hdr.O,
                                 A0 := BitVec.ofNat 32 hdr.A, pos0 := BitVec.ofNat 64 p8.toNat }
                      else
                        { s with M1 := BitVec.ofNat 32 hdr.M, I1 := BitVec.ofNat 32 hdr.I,
                                 L1 := BitVec.ofNat 32 hdr.L, O1 := BitVec.ofNat 32 hdr.O,
                                 A1 := BitVec.ofNat 32 hdr.A, pos1 := BitVec.ofNat 64 p8.toNat }
                    refine wp_join_group (ts := []) (fun () m' =>
                      (Eq ((toFdCtx s').At cx) ⋆ bytesMem bufPtr bs ⋆ R) m') ?_ ?_
                    · intro _ ⟨⟩ m' hm'
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine hQ true s' m' (fun _ => ⟨hdr, p8.toNat, hHdr, ?_⟩) ?_
                          · dsimp only [s']; split <;> rfl
                          · rw [fdCtxMem_eq_At]; exact hm'
                    · intro J hJ
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have heq : (isImpl == 0#32) = true := beq_iff_eq.mpr ‹isImpl = 0#32›
                            simp only [s', heq, ↓reduceIte, hdr, BitVec.ofNat_toNat,
                              BitVec.setWidth_eq, toFdCtx_set_M0, toFdCtx_set_I0, toFdCtx_set_L0,
                              toFdCtx_set_O0, toFdCtx_set_A0, toFdCtx_set_pos0] at *
                            framecalc
                        · ftactic =>
                            have hne : (isImpl == 0#32) = false := beq_false_of_ne ‹isImpl ≠ 0#32›
                            simp only [s', hne, Bool.false_eq_true, ↓reduceIte, hdr,
                              BitVec.ofNat_toNat, BitVec.setWidth_eq,
                              toFdCtx_set_M1, toFdCtx_set_I1,
                              toFdCtx_set_L1, toFdCtx_set_O1, toFdCtx_set_A1, toFdCtx_set_pos1] at *
                            framecalc
                all_goals
                  (ftactic =>
                    apply hQ false s _ (fun h => by cases h)
                    rw [fdCtxMem_eq_At]; framecalc)
            · intro J hJ
              sym =>
                fsteps_nogrp
                · ftactic => exact ⟨by simp [bufLen, ‹isImpl = 0#32›], by framecalc⟩
                · ftactic =>
                    have hne : (isImpl == 0#32) = false := beq_false_of_ne ‹isImpl ≠ 0#32›
                    exact ⟨by simp [bufLen, hne], by framecalc⟩
      · intro J hJ
        sym =>
          fsteps_nogrp
          · ftactic => exact ⟨by simp [bufPtr, ‹isImpl = 0#32›], by framecalc⟩
          · ftactic =>
              have hne : (isImpl == 0#32) = false := beq_false_of_ne ‹isImpl ≠ 0#32›
              exact ⟨by simp [bufPtr, hne], by framecalc⟩

/-- WP soundness proof for `fd_remap_gold_lit` against `fdRemapGoldLitSpec`. -/
public theorem fd_remap_gold_lit_wp (Γ : Env) :
    ∀ xs m Q X, fdRemapGoldLitSpec xs m Q X → Func.wp Γ fd_remap_gold_lit_body xs m Q X := by
  rintro ⟨cx, l, ⟨⟩⟩ m Q X ⟨s, rm, R, hM, hSum, hPiM, hMax, hm, hQ⟩
  rw [fdCtxMem_eq_At] at hm
  have hPiLen : (fdPiValList rm s.I0.toNat).length = s.I0.toNat := fdPiValList_length rm s.I0.toNat
  have hPiFit : (fdPiValList rm s.I0.toNat).length ≤ 2 ^ 61 := by
    have := s.I0.isLt; rw [hPiLen]; omega
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_join_group (ts := [i32])
        (fun (rn, ()) m' => m' = m ∧
          rn = (remapGoldNode s.I0.toNat s.L0.toNat s.n_pi_m.toNat rm.piConsts
            ((l >>> 1#32).toNat)).toBitVec)
        ?_ ?_
      · rintro _ ⟨rn, ⟨⟩⟩ m1 ⟨rfl, hrn⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            have hsft : (UInt32.ofBitVec l >>> 1).toNat = (l >>> 1#32).toNat := rfl
            rw [hrn, ← bv_xor_u32]
            simpa only [remapGoldLit, hsft] using hQ
      · intro J hJ
        sym =>
          fsteps_nogrp
          · ftactic =>
              have h0 : l.toNat >>> 1 = 0 := by
                have h := congrArg BitVec.toNat ‹l >>> 1#32 = 0#32›
                simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using h
              refine ⟨rfl, ?_⟩
              simp [remapGoldNode, h0]
          · ftactic =>
              refine wp_join_group (ts := [i32])
                (fun (rn, ()) m' => m' = m ∧
                  rn = (remapGoldNode s.I0.toNat s.L0.toNat s.n_pi_m.toNat rm.piConsts
                    ((l >>> 1#32).toNat)).toBitVec)
                (fun _ xs m1 h => by sym => fsteps_nogrp; ftactic => exact h) ?_
              intro J1 hJ1
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hNdNe : (l >>> 1#32).toNat ≠ 0 := fun h0 =>
                      ‹¬ l >>> 1#32 = 0#32› (BitVec.eq_of_toNat_eq h0)
                    have hNdLe : (l >>> 1#32).toNat ≤ s.I0.toNat :=
                      BitVec.le_def.mp ‹l >>> 1#32 ≤ s.I0›
                    have hSub1 : ((l >>> 1) - 1#32).toNat = (l >>> 1#32).toNat - 1 := by
                      rw [show l >>> 1 = l >>> 1#32 from rfl,
                        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                          show 1 ≤ (l >>> 1#32).toNat; omega))]
                      rfl
                    have hIdxLt : ((l >>> 1) - 1#32).toNat <
                        (fdPiValList rm s.I0.toNat).length := by
                      rw [hPiLen, hSub1]; omega
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group (ts := [i32])
                          (fun (rn, ()) m' => m' = m ∧
                            rn = (remapGoldNode s.I0.toNat s.L0.toNat s.n_pi_m.toNat rm.piConsts
                              ((l >>> 1#32).toNat)).toBitVec)
                          (fun _ xs m1 h => by sym => fsteps_nogrp; ftactic => exact h) ?_
                        intro J2 hJ2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hGet := fdPiValList_get rm s.I0.toNat
                                ((l >>> 1) - 1#32).toNat (by rw [← hPiLen]; exact hIdxLt)
                              have hPV : (fdPiValList rm s.I0.toNat)[((l >>> 1) - 1#32).toNat] =
                                  4294967295#32 := by assumption
                              rw [hGet, hSub1] at hPV
                              have hNone : piConstLookup rm.piConsts ((l >>> 1#32).toNat - 1) =
                                  none := by
                                cases hpc : piConstLookup rm.piConsts ((l >>> 1#32).toNat - 1)
                                · rfl
                                · rename_i b
                                  rw [hpc] at hPV
                                  exfalso; cases b <;> exact absurd hPV (by decide)
                              have hMaxN :
                                  s.n_pi_m.toNat + 1 + s.A0.toNat < fdCecMaxNodesNat := hMax
                              unfold fdCecMaxNodesNat at hMaxN
                              refine ⟨rfl, ?_⟩
                              simp only [remapGoldNode, hNdNe, hNdLe, hNone, beq_iff_eq, ↓reduceIte]
                              exact u32_ofNat_bv_eq _ _ (by omega) (by c0_bv_omega [hNdLe, hMaxN])
                          · ftactic =>
                              have hGet := fdPiValList_get rm s.I0.toNat
                                ((l >>> 1) - 1#32).toNat (by rw [← hPiLen]; exact hIdxLt)
                              have hPVNe : (fdPiValList rm s.I0.toNat)[((l >>> 1) - 1#32).toNat] ≠
                                  4294967295#32 := by assumption
                              rw [hGet, hSub1] at hPVNe
                              refine ⟨rfl, ?_⟩
                              simp only [remapGoldNode, hNdNe, hNdLe, beq_iff_eq, ↓reduceIte]
                              rw [hGet, hSub1]
                              cases hpc : piConstLookup rm.piConsts ((l >>> 1#32).toNat - 1)
                              · exfalso; rw [hpc] at hPVNe; exact hPVNe rfl
                              · rename_i b; cases b <;> rfl
                · ftactic =>
                    refine wp_join_group (ts := [i32])
                      (fun (rn, ()) m' => m' = m ∧
                        rn = (remapGoldNode s.I0.toNat s.L0.toNat s.n_pi_m.toNat rm.piConsts
                          ((l >>> 1#32).toNat)).toBitVec)
                      (fun _ xs m1 h => by sym => fsteps_nogrp; ftactic => exact h) ?_
                    intro J2 hJ2
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hNdNe : (l >>> 1#32).toNat ≠ 0 := fun h0 =>
                            ‹¬ l >>> 1#32 = 0#32› (BitVec.eq_of_toNat_eq h0)
                          have hNdGtI : ¬ (l >>> 1#32).toNat ≤ s.I0.toNat := fun hle =>
                            ‹¬ l >>> 1#32 ≤ s.I0› (BitVec.le_def.mpr hle)
                          have hMaxN : s.n_pi_m.toNat + 1 + s.A0.toNat < fdCecMaxNodesNat := hMax
                          unfold fdCecMaxNodesNat at hMaxN
                          have hIL32 : (s.I0 + s.L0).toNat = s.I0.toNat + s.L0.toNat := by
                            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                          have hNdLeIL : (l >>> 1#32).toNat ≤ s.I0.toNat + s.L0.toNat := by
                            rw [← hIL32]; exact BitVec.le_def.mp ‹l >>> 1#32 ≤ s.I0 + s.L0›
                          refine ⟨rfl, ?_⟩
                          simp only [remapGoldNode, hNdNe, hNdGtI, hNdLeIL, beq_iff_eq, ↓reduceIte]
                          exact u32_ofNat_bv_eq _ _ (by omega) (by c0_bv_omega [hNdLeIL, hMaxN])
                      · ftactic =>
                          have hNdNe : (l >>> 1#32).toNat ≠ 0 := fun h0 =>
                            ‹¬ l >>> 1#32 = 0#32› (BitVec.eq_of_toNat_eq h0)
                          have hNdGtI : ¬ (l >>> 1#32).toNat ≤ s.I0.toNat := fun hle =>
                            ‹¬ l >>> 1#32 ≤ s.I0› (BitVec.le_def.mpr hle)
                          have hMaxN : s.n_pi_m.toNat + 1 + s.A0.toNat < fdCecMaxNodesNat := hMax
                          unfold fdCecMaxNodesNat at hMaxN
                          have hIL32 : (s.I0 + s.L0).toNat = s.I0.toNat + s.L0.toNat := by
                            rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                          have hNdGtIL :
                              ¬ (l >>> 1#32).toNat ≤ s.I0.toNat + s.L0.toNat := fun hle =>
                            ‹¬ l >>> 1#32 ≤ s.I0 + s.L0› (BitVec.le_def.mpr (by rwa [hIL32]))
                          have hNdLeM :
                              (l >>> 1#32).toNat ≤ s.I0.toNat + s.L0.toNat + s.A0.toNat := by
                            rw [← hSum]
                            simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using hM
                          have hOutLt : 2 * (s.n_pi_m.toNat + 1 +
                              ((l >>> 1#32).toNat - (s.I0.toNat + s.L0.toNat + 1))) < 2 ^ 32 := by
                            omega
                          refine ⟨rfl, ?_⟩
                          simp only [remapGoldNode, hNdNe, hNdGtI, hNdGtIL, beq_iff_eq, ↓reduceIte]
                          apply u32_ofNat_bv_eq _ _ hOutLt
                          c0_bv_omega [hNdGtIL, hNdLeM, hMaxN]

/-- WP soundness proof for `fd_remap_impl_lit` against `fdRemapImplLitSpec`. -/
public theorem fd_remap_impl_lit_wp (Γ : Env) :
    ∀ xs m Q X, fdRemapImplLitSpec xs m Q X → Func.wp Γ fd_remap_impl_lit_body xs m Q X := by
  rintro ⟨cx, l, ⟨⟩⟩ m Q X ⟨s, rm, R, hWf, hM, hSum, hPiM, hMax, hm, hQ⟩
  rw [fdCtxMem_eq_At] at hm
  have hPiLen : (fdPiValList rm s.I0.toNat).length = s.I0.toNat := fdPiValList_length rm s.I0.toNat
  have hPiFit : (fdPiValList rm s.I0.toNat).length ≤ 2 ^ 61 := by
    have := s.I0.isLt; rw [hPiLen]; omega
  have hR1Len : (fdRemap1LatchList s.I0.toNat s.L0.toNat rm).length = s.L1.toNat := by
    rw [fdRemap1LatchList_length, hWf.entries_sz]
  have hR1Fit : (fdRemap1LatchList s.I0.toNat s.L0.toNat rm).length ≤ 2 ^ 61 := by
    have := s.L1.isLt; rw [hR1Len]; omega
  sym =>
    fsteps_nogrp
    tactic =>
      refine wp_join_group (ts := [i32])
        (fun (rn, ()) m' => m' = m ∧
          rn = (remapImplNode s.I0.toNat s.L0.toNat s.A0.toNat s.n_pi_m.toNat rm
            ((l >>> 1#32).toNat)).toBitVec)
        ?_ ?_
      · rintro _ ⟨rn, ⟨⟩⟩ m1 ⟨rfl, hrn⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            have hsft : (UInt32.ofBitVec l >>> 1).toNat = (l >>> 1#32).toNat := rfl
            rw [hrn, ← bv_xor_u32]
            simpa only [remapImplLit, hsft] using hQ
      · intro J hJ
        sym =>
          fsteps_nogrp
          · ftactic =>
              have h0 : l.toNat >>> 1 = 0 := by
                have h := congrArg BitVec.toNat ‹l >>> 1#32 = 0#32›
                simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using h
              refine ⟨rfl, ?_⟩
              simp [remapImplNode, h0]
          · ftactic =>
              refine wp_join_group (ts := [i32])
                (fun (rn, ()) m' => m' = m ∧
                  rn = (remapImplNode s.I0.toNat s.L0.toNat s.A0.toNat s.n_pi_m.toNat rm
                    ((l >>> 1#32).toNat)).toBitVec)
                (fun _ xs m1 h => by sym => fsteps_nogrp; ftactic => exact h) ?_
              intro J1 hJ1
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hNdNe : (l >>> 1#32).toNat ≠ 0 := fun h0 =>
                      ‹¬ l >>> 1#32 = 0#32› (BitVec.eq_of_toNat_eq h0)
                    have hNdLe : (l >>> 1#32).toNat ≤ s.I0.toNat :=
                      BitVec.le_def.mp ‹l >>> 1#32 ≤ s.I0›
                    have hSub1 : ((l >>> 1) - 1#32).toNat = (l >>> 1#32).toNat - 1 := by
                      rw [show l >>> 1 = l >>> 1#32 from rfl,
                        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                          show 1 ≤ (l >>> 1#32).toNat; omega))]
                      rfl
                    have hIdxLt : ((l >>> 1) - 1#32).toNat <
                        (fdPiValList rm s.I0.toNat).length := by
                      rw [hPiLen, hSub1]; omega
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        refine wp_join_group (ts := [i32])
                          (fun (rn, ()) m' => m' = m ∧
                            rn = (remapImplNode s.I0.toNat s.L0.toNat s.A0.toNat s.n_pi_m.toNat rm
                              ((l >>> 1#32).toNat)).toBitVec)
                          (fun _ xs m1 h => by sym => fsteps_nogrp; ftactic => exact h) ?_
                        intro J2 hJ2
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hGet := fdPiValList_get rm s.I0.toNat
                                ((l >>> 1) - 1#32).toNat (by rw [← hPiLen]; exact hIdxLt)
                              have hPV : (fdPiValList rm s.I0.toNat)[((l >>> 1) - 1#32).toNat] =
                                  4294967295#32 := by assumption
                              rw [hGet, hSub1] at hPV
                              have hNone : piConstLookup rm.piConsts ((l >>> 1#32).toNat - 1) =
                                  none := by
                                cases hpc : piConstLookup rm.piConsts ((l >>> 1#32).toNat - 1)
                                · rfl
                                · rename_i b
                                  rw [hpc] at hPV
                                  exfalso; cases b <;> exact absurd hPV (by decide)
                              have hMaxN : s.n_pi_m.toNat + 1 + (s.A0.toNat + s.A1.toNat) <
                                  fdCecMaxNodesNat := hMax
                              unfold fdCecMaxNodesNat at hMaxN
                              refine ⟨rfl, ?_⟩
                              simp only [remapImplNode, hNdNe, hNdLe, hNone, beq_iff_eq, ↓reduceIte]
                              exact u32_ofNat_bv_eq _ _ (by omega)
                                (by c0_bv_omega [hNdLe, hPiM, hMaxN])
                          · ftactic =>
                              have hGet := fdPiValList_get rm s.I0.toNat
                                ((l >>> 1) - 1#32).toNat (by rw [← hPiLen]; exact hIdxLt)
                              have hPVNe : (fdPiValList rm s.I0.toNat)[((l >>> 1) - 1#32).toNat] ≠
                                  4294967295#32 := by assumption
                              rw [hGet, hSub1] at hPVNe
                              refine ⟨rfl, ?_⟩
                              simp only [remapImplNode, hNdNe, hNdLe, beq_iff_eq, ↓reduceIte]
                              rw [hGet, hSub1]
                              cases hpc : piConstLookup rm.piConsts ((l >>> 1#32).toNat - 1)
                              · exfalso; rw [hpc] at hPVNe; exact hPVNe rfl
                              · rename_i b; cases b <;> rfl
                · ftactic =>
                    refine wp_join_group (ts := [i32])
                      (fun (rn, ()) m' => m' = m ∧
                        rn = (remapImplNode s.I0.toNat s.L0.toNat s.A0.toNat s.n_pi_m.toNat rm
                          ((l >>> 1#32).toNat)).toBitVec)
                      (fun _ xs m1 h => by sym => fsteps_nogrp; ftactic => exact h) ?_
                    intro J2 hJ2
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hNdNe : (l >>> 1#32).toNat ≠ 0 := fun h0 =>
                            ‹¬ l >>> 1#32 = 0#32› (BitVec.eq_of_toNat_eq h0)
                          have hNdGtI : ¬ (l >>> 1#32).toNat ≤ s.I0.toNat := fun hle =>
                            ‹¬ l >>> 1#32 ≤ s.I0› (BitVec.le_def.mpr hle)
                          have hMaxN : s.n_pi_m.toNat + 1 + (s.A0.toNat + s.A1.toNat) <
                              fdCecMaxNodesNat := hMax
                          unfold fdCecMaxNodesNat at hMaxN
                          have hSum32 : s.I0.toNat + s.L1.toNat < 2 ^ 32 := by
                            have := s.M1.isLt; omega
                          have hIL32 : (s.I0 + s.L1).toNat = s.I0.toNat + s.L1.toNat := by
                            rw [BitVec.toNat_add, Nat.mod_eq_of_lt hSum32]
                          have hNdLeIL : (l >>> 1#32).toNat ≤ s.I0.toNat + s.L1.toNat := by
                            rw [← hIL32]; exact BitVec.le_def.mp ‹l >>> 1#32 ≤ s.I0 + s.L1›
                          have hSub : ((l >>> 1) - (s.I0 + 1#32)).toNat =
                              (l >>> 1#32).toNat - (s.I0.toNat + 1) := by
                            have hI1 : (s.I0 + 1#32).toNat = s.I0.toNat + 1 := by
                              rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                                Nat.mod_eq_of_lt (by omega)]
                            rw [show l >>> 1 = l >>> 1#32 from rfl,
                              BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hI1]; omega)), hI1]
                          have hIdxLt : ((l >>> 1) - (s.I0 + 1#32)).toNat <
                              (fdRemap1LatchList s.I0.toNat s.L0.toNat rm).length := by
                            rw [hR1Len, hSub]; omega
                          have hIdxL : ((l >>> 1) - (s.I0 + 1#32)).toNat < rm.entries.size := by
                            have := hIdxLt
                            rw [fdRemap1LatchList_length] at this
                            exact this
                          have hGet := fdRemap1LatchList_get s.I0.toNat s.L0.toNat rm
                            ((l >>> 1 - (s.I0 + 1#32)).toNat) hIdxL
                          have hNdLeIR : (l >>> 1#32).toNat ≤
                              s.I0.toNat + rm.entries.size := by
                            rw [hWf.entries_sz]; exact hNdLeIL
                          have hIdxSz :
                              (l >>> 1#32).toNat - (s.I0.toNat + 1) < rm.entries.size := by
                            rw [← hSub]; exact hIdxL
                          have hGetD :
                              rm.entries.getD ((l >>> 1#32).toNat - (s.I0.toNat + 1)) .free =
                                rm.entries[(l >>> 1#32).toNat - (s.I0.toNat + 1)] := by
                            unfold Array.getD
                            split
                            · rfl
                            · exact absurd hIdxSz ‹_›
                          have hEnt : rm.entries[((l >>> 1) - (s.I0 + 1#32)).toNat] =
                              rm.entries[(l >>> 1#32).toNat - (s.I0.toNat + 1)] := by
                            have : (⟨((l >>> 1) - (s.I0 + 1#32)).toNat, hIdxL⟩ :
                                Fin rm.entries.size) =
                                ⟨(l >>> 1#32).toNat - (s.I0.toNat + 1), hIdxSz⟩ :=
                              Fin.ext hSub
                            exact congrArg (fun k : Fin rm.entries.size => rm.entries[k.val]) this
                          refine ⟨rfl, ?_⟩
                          simp only [remapImplNode, hNdNe, hNdGtI, hNdLeIR, beq_iff_eq,
                            ↓reduceIte, hGetD]
                          rw [hGet, hEnt]
                          cases rm.entries[(l >>> 1#32).toNat - (s.I0.toNat + 1)] with
                          | goldBit idx inv => rfl
                          | constVal val => cases val <;> rfl
                          | free => rw [hSub]
                      · ftactic =>
                          have hNdNe : (l >>> 1#32).toNat ≠ 0 := fun h0 =>
                            ‹¬ l >>> 1#32 = 0#32› (BitVec.eq_of_toNat_eq h0)
                          have hNdGtI : ¬ (l >>> 1#32).toNat ≤ s.I0.toNat := fun hle =>
                            ‹¬ l >>> 1#32 ≤ s.I0› (BitVec.le_def.mpr hle)
                          have hMaxN : s.n_pi_m.toNat + 1 + (s.A0.toNat + s.A1.toNat) <
                              fdCecMaxNodesNat := hMax
                          unfold fdCecMaxNodesNat at hMaxN
                          have hSum32 : s.I0.toNat + s.L1.toNat < 2 ^ 32 := by
                            have := s.M1.isLt; omega
                          have hIL32 : (s.I0 + s.L1).toNat = s.I0.toNat + s.L1.toNat := by
                            rw [BitVec.toNat_add, Nat.mod_eq_of_lt hSum32]
                          have hNdGtIL :
                              ¬ (l >>> 1#32).toNat ≤ s.I0.toNat + s.L1.toNat := fun hle =>
                            ‹¬ l >>> 1#32 ≤ s.I0 + s.L1› (BitVec.le_def.mpr (by rwa [hIL32]))
                          have hNdGtIR : ¬ (l >>> 1#32).toNat ≤ s.I0.toNat + rm.entries.size := by
                            rw [hWf.entries_sz]; exact hNdGtIL
                          have hNdLeM :
                              (l >>> 1#32).toNat ≤ s.I0.toNat + s.L1.toNat + s.A1.toNat := by
                            rw [← hSum]
                            simpa [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using hM
                          have hOutLt : 2 * (s.n_pi_m.toNat + 1 + s.A0.toNat +
                              ((l >>> 1#32).toNat - (s.I0.toNat + rm.entries.size + 1))) <
                              2 ^ 32 := by
                            rw [hWf.entries_sz]; omega
                          refine ⟨rfl, ?_⟩
                          simp only [remapImplNode, hNdNe, hNdGtI, hNdGtIR, beq_iff_eq, ↓reduceIte]
                          apply u32_ofNat_bv_eq _ _ hOutLt
                          rw [hWf.entries_sz]
                          c0_bv_omega [hNdGtIL, hNdLeM, hMaxN]

public theorem parseAigerHdr_props {bs : List UInt8} {hdr : AigerHdr} {pos : Nat}
    (h : parseAigerHdr bs = some (hdr, pos)) :
    hdr.M ≤ aigerMaxM ∧ hdr.M = hdr.I + hdr.L + hdr.A := by
  simp only [parseAigerHdr, Bind.bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, h⟩
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    cases h
    exact hc
  · cases h

public theorem latch_prefix_push {curLnxt : List (BitVec 32)} {accNxt : Array UInt32}
    {idx : Nat} {nxt : BitVec 32} (hIdx : idx < curLnxt.length) (hAcc : accNxt.size = idx)
    (hPref : ∀ k, k < idx → curLnxt.getD k 0#32 = (accNxt.getD k 0).toBitVec) :
    ∀ k, k < idx + 1 →
      (curLnxt.set idx nxt).getD k 0#32 =
        ((accNxt.push (UInt32.ofBitVec nxt)).getD k 0).toBitVec := by
  intro k hk
  by_cases hlt : k < idx
  · have hkl : k < (curLnxt.set idx nxt).length := by simp; omega
    have hka : k < (accNxt.push (UInt32.ofBitVec nxt)).size := by simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some,
      List.getElem_set_ne (by omega)]
    rw [Array.getD, dite_eq_left_of_eq_true (eq_true hka)]
    change curLnxt[k]'(by omega) = ((accNxt.push (UInt32.ofBitVec nxt))[k]'hka).toBitVec
    rw [Array.getElem_push_lt (by omega)]
    have h := hPref k hlt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < curLnxt.length),
      Option.getD_some, Array.getD,
      dite_eq_left_of_eq_true (eq_true (by omega : k < accNxt.size))] at h
    exact h
  · have hkeq : k = idx := by omega
    subst hkeq
    have hkl : k < (curLnxt.set k nxt).length := by simp; omega
    have hka : k < (accNxt.push (UInt32.ofBitVec nxt)).size := by simp; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some,
      List.getElem_set_self (by omega)]
    rw [Array.getD, dite_eq_left_of_eq_true (eq_true hka)]
    change nxt = ((accNxt.push (UInt32.ofBitVec nxt))[k]'hka).toBitVec
    rw [Array.getElem_push]
    split
    · exact absurd ‹_› (by omega)
    · rfl

public theorem list_eq_map_toBitVec_of_prefix {xs : List (BitVec 32)} {acc : Array UInt32}
    {n : Nat} (hLen : xs.length = n) (hAcc : acc.size = n)
    (hPref : ∀ k, k < n → xs.getD k 0#32 = (acc.getD k 0).toBitVec) :
    xs = acc.toList.map UInt32.toBitVec := by
  apply List.ext_getElem
  · simp [hLen, hAcc]
  · intro i hi1 hi2
    simp only [List.getElem_map, Array.getElem_toList]
    have h := hPref i (by omega)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Array.getD,
      (by omega : i < acc.size)] using h

private theorem parseLatchesAux_step_nl {bs : List UInt8} {I M total idx pos pos1 : Nat}
    {accNxt : Array UInt32} {accRst : Array LatchReset} {nxt : UInt32}
    (hIdx : idx < total) (hDec : parseDec bs pos = some (nxt, pos1))
    (hMax : nxt.toNat ≤ 2 * M + 1) (hPos : pos1 < bs.length) (hCh : bs[pos1] = 10) :
    parseLatchesAux bs I M total idx pos accNxt accRst =
      parseLatchesAux bs I M total (idx + 1) (pos1 + 1) (accNxt.push nxt) (accRst.push .zero) := by
  conv => lhs; unfold parseLatchesAux
  have hN : ¬ 2 * M + 1 < nxt.toNat := by omega
  simp only [hIdx, ↓reduceDIte, hDec, hN, ↓reduceIte, hPos, hCh, beq_self_eq_true]

private theorem parseLatchesAux_step_sp {bs : List UInt8} {I M total idx pos pos1 pos2 pos3 : Nat}
    {accNxt : Array UInt32} {accRst : Array LatchReset} {nxt rst : UInt32} {lr : LatchReset}
    (hIdx : idx < total) (hDec : parseDec bs pos = some (nxt, pos1))
    (hMax : nxt.toNat ≤ 2 * M + 1) (hPos : pos1 < bs.length) (hCh : bs[pos1] = 32)
    (hDecR : parseDec bs (pos1 + 1) = some (rst, pos2)) (hChNl : parseCh bs pos2 10 = some pos3)
    (hLr : (if rst == 0 then some LatchReset.zero
            else if rst == 1 then some LatchReset.one
            else if rst.toNat == 2 * (I + 1 + idx) then some LatchReset.undef
            else none) = some lr) :
    parseLatchesAux bs I M total idx pos accNxt accRst =
      parseLatchesAux bs I M total (idx + 1) pos3 (accNxt.push nxt) (accRst.push lr) := by
  conv => lhs; unfold parseLatchesAux
  have hN : ¬ 2 * M + 1 < nxt.toNat := by omega
  have hNe10 : (bs[pos1] == 10) = false := by simp [hCh]
  have hEq32 : (bs[pos1] == 32) = true := by simp [hCh]
  simp only [hIdx, ↓reduceDIte, hDec, hN, ↓reduceIte, hPos, hNe10, Bool.false_eq_true, hEq32,
    hDecR, hChNl]
  simp only [hLr]

private theorem u8_eq_of_zext_nat {b : UInt8} {k : Nat} (hk : k < 256)
    (h : BitVec.setWidth 32 b.toBitVec = BitVec.ofNat 32 k) : b = UInt8.ofNat k := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have h32 := congrArg BitVec.toNat h
  have hbt := b.toNat_lt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)] at h32
  simpa [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hk] using h32

private theorem fd_parse_latches_core (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec)
    (cx : BitVec 64) (isImpl : BitVec 32) (m : Mem 64) (Q : Post [.bool]) (X : XPost)
    (s : FdCtxState) (bufPtr bufLen pos0 : BitVec 64) (vI vL vM : BitVec 32)
    (lnxtPtr : BitVec 64) (hdr : AigerHdr) (lnxtInit : List (BitVec 32))
    (bufBytes : List UInt8) (Rloop : Mem 64 → Prop)
    (hPtr0 : isImpl = 0#32 → bufPtr = s.aig0_ptr) (hPtr1 : isImpl ≠ 0#32 → bufPtr = s.aig1_ptr)
    (hLen0 : isImpl = 0#32 → bufLen = s.aig0_len) (hLen1 : isImpl ≠ 0#32 → bufLen = s.aig1_len)
    (hPos0 : isImpl = 0#32 → pos0 = s.pos0) (hPos1 : isImpl ≠ 0#32 → pos0 = s.pos1)
    (hI0 : isImpl = 0#32 → vI = s.I0) (hI1 : isImpl ≠ 0#32 → vI = s.I1)
    (hL0 : isImpl = 0#32 → vL = s.L0) (hL1 : isImpl ≠ 0#32 → vL = s.L1)
    (hM0 : isImpl = 0#32 → vM = s.M0) (hM1 : isImpl ≠ 0#32 → vM = s.M1)
    (hLn0 : isImpl = 0#32 → lnxtPtr = s.lnxt0) (hLn1 : isImpl ≠ 0#32 → lnxtPtr = s.lnxt1)
    (hBufLen : bufLen.toNat = bufBytes.length)
    (hBufNoWrap : bufPtr.toNat + bufLen.toNat < 2 ^ 64)
    (hBufFit : bufBytes.length ≤ 2 ^ 64)
    (hHdrProps : hdr.M ≤ aigerMaxM ∧ hdr.M = hdr.I + hdr.L + hdr.A)
    (hVI : vI.toNat = hdr.I) (hVL : vL.toNat = hdr.L) (hVM : vM.toNat = hdr.M)
    (hLnxtLen : lnxtInit.length = hdr.L) (hLnxtFit : lnxtInit.length ≤ 2 ^ 61)
    (hmLoop :
      (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
        array (t := i32) lnxtPtr lnxtInit ⋆ Rloop) m)
    (hRetFalse :
      ∀ (lnxt' : List (BitVec 32)) m', lnxt'.length = hdr.L →
        (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
          array (t := i32) lnxtPtr lnxt' ⋆ Rloop) m' → Q (false, ()) m')
    (hRetTrue :
      ∀ (pCur : BitVec 64) (lnxt' : List (BitVec 32)) (accNxt : Array UInt32)
        (accRst : Array LatchReset) m',
        lnxt'.length = hdr.L → lnxt' = accNxt.toList.map UInt32.toBitVec →
        parseLatchesAux bufBytes hdr.I hdr.M hdr.L 0 pos0.toNat #[] #[] =
          some (accNxt, accRst, pCur.toNat) →
        (Eq ((toFdCtx (if isImpl == 0#32 then { s with pos0 := pCur }
                        else { s with pos1 := pCur })).At cx) ⋆
          bytesMem bufPtr bufBytes ⋆ array (t := i32) lnxtPtr lnxt' ⋆ Rloop) m' →
        Q (true, ()) m') :
    Func.wp Γ fd_parse_latches_body (cx, isImpl, ()) m Q X := by
  have hTakeBuf : bufBytes.take bufLen.toNat = bufBytes := by rw [hBufLen, List.take_length]
  have hMaxM : hdr.M ≤ aigerMaxM := hHdrProps.1
  unfold aigerMaxM at hMaxM
  have hMaxLit : (2#32 * vM + 1#32).toNat = 2 * hdr.M + 1 := by c0_bv_omega [hVM, hMaxM]
  sym =>
    tactic =>
      refine wp_join_group (ts := [i64])
        (fun (b, ()) m' => b = bufPtr ∧
          (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
            array (t := i32) lnxtPtr lnxtInit ⋆ Rloop) m')
        ?_ (fun _ _ => by
          sym =>
            fsteps_nogrp
            · ftactic => exact ⟨(hPtr0 ‹_›).symm, hmLoop⟩
            · ftactic => exact ⟨(hPtr1 ‹_›).symm, hmLoop⟩)
      rintro _ ⟨b, ⟨⟩⟩ m1 ⟨hb, hm1⟩; subst b
      sym =>
        tactic =>
          refine wp_join_group (ts := [i64])
            (fun (n, ()) m' => n = bufLen ∧
              (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
                array (t := i32) lnxtPtr lnxtInit ⋆ Rloop) m')
            ?_ (fun _ _ => by
              sym =>
                fsteps_nogrp
                · ftactic => exact ⟨(hLen0 ‹_›).symm, hm1⟩
                · ftactic => exact ⟨(hLen1 ‹_›).symm, hm1⟩)
          rintro _ ⟨n, ⟨⟩⟩ m2 ⟨hn, hm2⟩; subst n
          sym =>
            tactic =>
              refine wp_join_group (ts := [i64])
                (fun (p, ()) m' => p = pos0 ∧
                  (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
                    array (t := i32) lnxtPtr lnxtInit ⋆ Rloop) m')
                ?_ (fun _ _ => by
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact ⟨(hPos0 ‹_›).symm, hm2⟩
                    · ftactic => exact ⟨(hPos1 ‹_›).symm, hm2⟩)
              rintro _ ⟨pInit, ⟨⟩⟩ m3 ⟨hpI, hm3⟩; subst pInit
              sym =>
                tactic =>
                  refine wp_join_group (ts := [i32])
                    (fun (v, ()) m' => v = vI ∧
                      (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
                        array (t := i32) lnxtPtr lnxtInit ⋆ Rloop) m')
                    ?_ (fun _ _ => by
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact ⟨(hI0 ‹_›).symm, hm3⟩
                        · ftactic => exact ⟨(hI1 ‹_›).symm, hm3⟩)
                  rintro _ ⟨iInit, ⟨⟩⟩ m4 ⟨hiI, hm4⟩; subst iInit
                  sym =>
                    tactic =>
                      refine wp_join_group (ts := [i32])
                        (fun (v, ()) m' => v = vL ∧
                          (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
                            array (t := i32) lnxtPtr lnxtInit ⋆ Rloop) m')
                        ?_ (fun _ _ => by
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact ⟨(hL0 ‹_›).symm, hm4⟩
                            · ftactic => exact ⟨(hL1 ‹_›).symm, hm4⟩)
                      rintro _ ⟨lInit, ⟨⟩⟩ m5 ⟨hlI, hm5⟩; subst lInit
                      sym =>
                        tactic =>
                          refine wp_join_group (ts := [i32])
                            (fun (v, ()) m' => v = vM ∧
                              (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
                                array (t := i32) lnxtPtr lnxtInit ⋆ Rloop) m')
                            ?_ (fun _ _ => by
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact ⟨(hM0 ‹_›).symm, hm5⟩
                                · ftactic => exact ⟨(hM1 ‹_›).symm, hm5⟩)
                          rintro _ ⟨mInit, ⟨⟩⟩ m6 ⟨hmI, hm6⟩; subst mInit
                          sym =>
                            tactic =>
                              refine wp_join_group (ts := [i64])
                                (fun (v, ()) m' => v = lnxtPtr ∧
                                  (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
                                    array (t := i32) lnxtPtr lnxtInit ⋆ Rloop) m')
                                ?_ (fun _ _ => by
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => exact ⟨(hLn0 ‹_›).symm, hm6⟩
                                    · ftactic => exact ⟨(hLn1 ‹_›).symm, hm6⟩)
                              rintro _ ⟨lnxtInitPtr, ⟨⟩⟩ m7 ⟨hlnI, hm7⟩; subst lnxtInitPtr
                              sym =>
                                fsteps_nogrp
                                floop (pCur : BitVec 64) (idx : BitVec 32) (_ok : Bool)
                                    (_nxt : BitVec 32) (_rst : BitVec 32)
                                  ghost (curLnxt : List (BitVec 32)) (accNxt : Array UInt32)
                                    (accRst : Array LatchReset)
                                  inv
                                    (hIdx : idx.toNat ≤ hdr.L)
                                    (hLen : curLnxt.length = hdr.L)
                                    (hAcc : accNxt.size = idx.toNat)
                                    (hPref : ∀ k, k < idx.toNat →
                                      curLnxt.getD k 0#32 = (accNxt.getD k 0).toBitVec)
                                    (hParse :
                                      parseLatchesAux bufBytes hdr.I hdr.M hdr.L 0
                                          pos0.toNat #[] #[] =
                                        parseLatchesAux bufBytes hdr.I hdr.M hdr.L idx.toNat
                                          pCur.toNat accNxt accRst)
                                  mem (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
                                    array (t := i32) lnxtPtr curLnxt ⋆ Rloop)
                                  decreasing (hdr.L - idx.toNat)
                                · fsteps_nogrp
                                  ftactic =>
                                    refine ⟨(lnxtInit, #[], #[]), Nat.zero_le _, hLnxtLen,
                                      rfl, fun _ hk => absurd hk (Nat.not_lt_zero _), rfl, hm7⟩
                                · fsteps_nogrp
                                  · fcall hPnum
                                    fsteps_nogrp
                                    · ftactic => apply hRetFalse curLnxt _ hLen; framecalc
                                    · ftactic => apply hRetFalse curLnxt _ hLen; framecalc
                                    · ftactic =>
                                        rename_i ok1 p1 nxt1 hNumT hNumF hk1 hNxtLe
                                        have hIdxLt : idx.toNat < hdr.L := by
                                          have : idx.toNat < vL.toNat := BitVec.lt_def.mp ‹idx < vL›
                                          omega
                                        have hp1Lt : p1.toNat < bufBytes.length := by
                                          have hlt : p1.toNat < bufLen.toNat :=
                                            Nat.lt_of_not_le (fun hle => hc (BitVec.le_def.mpr hle))
                                          omega
                                        have hp1Add : (p1 + 1).toNat = p1.toNat + 1 := by
                                          have := hBufNoWrap
                                          c0_bv_omega [hp1Lt, hBufLen]
                                        have hNxt1Le : nxt1.toNat ≤ 2 * hdr.M + 1 := by
                                          have : ¬ 2#32 * vM + 1#32 < nxt1 := hNxtLe
                                          rw [BitVec.lt_def, hMaxLit] at this
                                          omega
                                        have hNum1 : parseDec bufBytes pCur.toNat =
                                            some (UInt32.ofBitVec nxt1, p1.toNat) := by
                                          simpa [hTakeBuf] using hNumT hk1
                                        rw [bytesMem_eq_bytes bufPtr bufBytes hBufFit] at *
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            rw [← bytesMem_eq_bytes bufPtr bufBytes hBufFit] at *
                                            refine wp_join_group (ts := [i64, .bool, i32])
                                              (fun (pAfter, _, _, ()) m' =>
                                                (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
                                                  array (t := i32) lnxtPtr curLnxt ⋆ Rloop) m' ∧
                                                ∃ lr : LatchReset,
                                                  parseLatchesAux bufBytes hdr.I hdr.M hdr.L 0
                                                    pos0.toNat #[] #[] =
                                                  parseLatchesAux bufBytes hdr.I hdr.M hdr.L
                                                    (idx.toNat + 1) pAfter.toNat
                                                    (accNxt.push (UInt32.ofBitVec nxt1))
                                                    (accRst.push lr))
                                              ?_ ?_
                                            · rintro _ ⟨pAfter, okJ, rstJ, ⟨⟩⟩ mJ ⟨hmJ, lr, hPNext⟩
                                              have hCurFit : curLnxt.length ≤ 2 ^ 61 := by
                                                rw [hLen, ← hLnxtLen]; exact hLnxtFit
                                              have hIdxCur : idx.toNat < curLnxt.length := by omega
                                              have hIdxAdd : (idx + 1).toNat = idx.toNat + 1 := by
                                                have := vL.isLt; c0_bv_omega [hIdxLt, hVL]
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  refine ⟨(curLnxt.set idx.toNat nxt1,
                                                      accNxt.push (UInt32.ofBitVec nxt1),
                                                      accRst.push lr),
                                                    ⟨by rw [hIdxAdd]; omega, by simp [hLen],
                                                      by simp [hAcc],
                                                      fun k hk => by
                                                        rw [hIdxAdd] at hk
                                                        exact latch_prefix_push (nxt := nxt1)
                                                          hIdxCur
                                                          hAcc hPref k hk,
                                                      by rw [hIdxAdd]; exact hPNext,
                                                      by framecalc⟩,
                                                    by rw [hIdxAdd]; omega⟩
                                            · intro J2 hJ2
                                              have hByteCh :
                                                  BitVec.ofInt 8 (Int.ofBytes
                                                    ((bufBytes.drop p1.toNat).take 1)) =
                                                    (bufBytes[p1.toNat]'hp1Lt).toBitVec := by
                                                rw [FC.ofInt_ofBytes_take1 bufBytes p1.toNat hp1Lt]
                                              sym =>
                                                fsteps_nogrp
                                                · fcall hPnum
                                                  fsteps_nogrp
                                                  · fcall hPch
                                                    fsteps_nogrp
                                                    · ftactic =>
                                                        apply hRetFalse curLnxt _ hLen; framecalc
                                                    · ftactic =>
                                                        rename_i hCh32Raw ok2 p2 rst2 hN2T hN2F hk2
                                                          ok3 p3 hC3T hC3F hk3 hNe0 hNe1
                                                        have hCh32 : bufBytes[p1.toNat] = 32 :=
                                                          u8_eq_of_zext_nat (by decide) (by
                                                            simpa +zetaDelta [hByteCh] using
                                                              hCh32Raw)
                                                        have hEq2' : rst2 = 2 * (vI + 1 + idx) := hc
                                                        have hNe0' : (UInt32.ofBitVec rst2 == 0) =
                                                            false :=
                                                          beq_false_of_ne (fun heq =>
                                                            hNe0 (congrArg UInt32.toBitVec heq))
                                                        have hNe1' : (UInt32.ofBitVec rst2 == 1) =
                                                            false :=
                                                          beq_false_of_ne (fun heq =>
                                                            hNe1 (congrArg UInt32.toBitVec heq))
                                                        have h2Eq : (UInt32.ofBitVec rst2).toNat =
                                                            2 * (hdr.I + 1 + idx.toNat) := by
                                                          have hSum :
                                                              hdr.I + 1 + idx.toNat < 2 ^ 31 := by
                                                            omega
                                                          rw [u32_ofBV_toNat, hEq2']
                                                          c0_bv_omega [hVI, hSum]
                                                        have hDecR :
                                                            parseDec bufBytes (p1.toNat + 1) =
                                                              some
                                                                (UInt32.ofBitVec rst2,
                                                                p2.toNat) := by
                                                          simpa [hTakeBuf, hp1Add] using hN2T hk2
                                                        have hChNl : parseCh bufBytes p2.toNat 10 =
                                                            some p3.toNat := by
                                                          simpa [hTakeBuf] using hC3T hk3
                                                        refine ⟨by framecalc, .undef, ?_⟩
                                                        rw [hParse]
                                                        exact parseLatchesAux_step_sp hIdxLt hNum1
                                                          hNxt1Le hp1Lt hCh32 hDecR hChNl
                                                          (by simp [hNe0', hNe1', h2Eq])
                                                    · ftactic =>
                                                        rename_i hCh32Raw ok2 p2 rst2 hN2T hN2F hk2
                                                          ok3 p3 hC3T hC3F hk3 hNe0
                                                        have hCh32 : bufBytes[p1.toNat] = 32 :=
                                                          u8_eq_of_zext_nat (by decide) (by
                                                            simpa +zetaDelta [hByteCh] using
                                                              hCh32Raw)
                                                        have hEq1' : rst2 = 1 := hc
                                                        have hNe0' : (UInt32.ofBitVec rst2 == 0) =
                                                            false :=
                                                          beq_false_of_ne (fun heq =>
                                                            hNe0 (congrArg UInt32.toBitVec heq))
                                                        have hEq1U : UInt32.ofBitVec rst2 = 1 :=
                                                          UInt32.eq_of_toBitVec_eq hEq1'
                                                        have hDecR :
                                                            parseDec bufBytes (p1.toNat + 1) =
                                                              some
                                                                (UInt32.ofBitVec rst2,
                                                                p2.toNat) := by
                                                          simpa [hTakeBuf, hp1Add] using hN2T hk2
                                                        have hChNl : parseCh bufBytes p2.toNat 10 =
                                                            some p3.toNat := by
                                                          simpa [hTakeBuf] using hC3T hk3
                                                        refine ⟨by framecalc, .one, ?_⟩
                                                        rw [hParse]
                                                        exact parseLatchesAux_step_sp hIdxLt hNum1
                                                          hNxt1Le hp1Lt hCh32 hDecR hChNl
                                                          (by simp [hEq1U])
                                                    · ftactic =>
                                                        rename_i hCh32Raw ok2 p2 rst2 hN2T hN2F hk2
                                                          ok3 p3 hC3T hC3F hk3
                                                        have hCh32 : bufBytes[p1.toNat] = 32 :=
                                                          u8_eq_of_zext_nat (by decide) (by
                                                            simpa +zetaDelta [hByteCh] using
                                                              hCh32Raw)
                                                        have hEq0' : rst2 = 0 := hc
                                                        have hEq0U : UInt32.ofBitVec rst2 = 0 :=
                                                          UInt32.eq_of_toBitVec_eq hEq0'
                                                        have hDecR :
                                                            parseDec bufBytes (p1.toNat + 1) =
                                                              some
                                                                (UInt32.ofBitVec rst2,
                                                                p2.toNat) := by
                                                          simpa [hTakeBuf, hp1Add] using hN2T hk2
                                                        have hChNl : parseCh bufBytes p2.toNat 10 =
                                                            some p3.toNat := by
                                                          simpa [hTakeBuf] using hC3T hk3
                                                        refine ⟨by framecalc, .zero, ?_⟩
                                                        rw [hParse]
                                                        exact parseLatchesAux_step_sp hIdxLt hNum1
                                                          hNxt1Le hp1Lt hCh32 hDecR hChNl
                                                          (by simp [hEq0U])
                                                    · ftactic =>
                                                        apply hRetFalse curLnxt _ hLen; framecalc
                                                  · ftactic =>
                                                     apply hRetFalse curLnxt _ hLen; framecalc
                                                · ftactic =>
                                                    apply hRetFalse curLnxt _ hLen; framecalc
                                                · ftactic =>
                                                    have hCh10 : bufBytes[p1.toNat] = 10 := by
                                                      have h0 : BitVec.setWidth 32
                                                          (bufBytes[p1.toNat]'hp1Lt).toBitVec =
                                                          10#32 := by
                                                        simpa +zetaDelta [hByteCh] using hc
                                                      exact u8_eq_of_zext_nat (by decide) h0
                                                    refine ⟨by framecalc, .zero, ?_⟩
                                                    rw [hParse, hp1Add]
                                                    exact parseLatchesAux_step_nl hIdxLt hNum1
                                                      hNxt1Le hp1Lt hCh10
                                    · ftactic => apply hRetFalse curLnxt _ hLen; framecalc
                                  · ftactic =>
                                      refine wp_join_group (ts := [])
                                        (fun () m' =>
                                          (Eq ((toFdCtx (if isImpl == 0#32 then
                                              { s with pos0 := pCur } else
                                              { s with pos1 := pCur })).At cx) ⋆
                                            bytesMem bufPtr bufBytes ⋆
                                            array (t := i32) lnxtPtr curLnxt ⋆ Rloop) m')
                                        ?_ ?_
                                      · rintro _ ⟨⟩ mEnd hmEnd
                                        have hIdxEq : idx.toNat = hdr.L := by
                                          have : ¬ idx.toNat < vL.toNat := by
                                            intro hlt
                                            apply ‹¬ idx < vL›
                                            exact BitVec.lt_def.mpr hlt
                                          omega
                                        have hArr := list_eq_map_toBitVec_of_prefix hLen
                                          (by rw [hAcc, hIdxEq]) (by simpa [hIdxEq] using hPref)
                                        have hEnd :
                                            parseLatchesAux bufBytes hdr.I hdr.M hdr.L 0 pos0.toNat
                                              #[] #[] = some (accNxt, accRst, pCur.toNat) := by
                                          rw [hParse]; unfold parseLatchesAux
                                          simp [hIdxEq]
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            exact hRetTrue pCur curLnxt accNxt accRst mEnd hLen hArr
                                              hEnd hmEnd
                                      · intro J hJ
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hEq : (if isImpl == 0#32 then
                                                  { s with pos0 := pCur } else
                                                  { s with pos1 := pCur }) =
                                                  { s with pos0 := pCur } := by
                                                simp [‹isImpl = 0#32›]
                                              rw [hEq]
                                              framecalc
                                          · ftactic =>
                                              have hEq : (if isImpl == 0#32 then
                                                  { s with pos0 := pCur } else
                                                  { s with pos1 := pCur }) =
                                                  { s with pos1 := pCur } := by
                                                simp [beq_false_of_ne ‹isImpl ≠ 0#32›]
                                              rw [hEq]
                                              framecalc

/-- WP soundness proof for `fd_parse_latches` against `fdParseLatchesSpec`. -/
public theorem fd_parse_latches_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, fdParseLatchesSpec xs m Q X → Func.wp Γ fd_parse_latches_body xs m Q X := by
  rintro ⟨cx, isImpl, ⟨⟩⟩ m Q X
    ⟨s, aig0Bs, aig1Bs, rmapBs, cec2Bs, piVal, r1Latch, lnxt0, out0, lnxt1, out1, hdr0, hdr1, rm,
      R, hInit, hm, hQ⟩
  rcases hInit with
    ⟨⟨_, hHdr0⟩, ⟨_, hHdr1⟩, hRmap, hIEq, hOEq, hOBd, hM0, hI0, hL0, hO0, hA0,
     hM1, hI1, hL1, hO1, hA1, hNF, hNM, hNP, hNPiM, hNGM, hNOM, hNOBd, hMaxN,
     hCecLen, hCecBs, hPiLen, hR1Len, hL0Len, hO0Len, hL1Len, hO1Len, hLay⟩
  rcases parseAigerHdr_props hHdr0 with ⟨hM0Max, hM0Sum⟩
  rcases parseAigerHdr_props hHdr1 with ⟨hM1Max, hM1Sum⟩
  rcases hLay with ⟨hA0Len, hA1Len, _, _, _, hNw0, hNw1, _⟩
  by_cases hIs : isImpl = 0#32
  · have hIsB : (isImpl == 0#32) = true := by simp [hIs]
    simp only [hIsB, ↓reduceIte] at hQ
    unfold fdArenaMem at hm
    dsimp only at hm
    let Rloop := bytesMem s.aig1_ptr aig1Bs ⋆ bytesMem s.work_ptr cec2Bs ⋆
      region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length)
        (align8Nat s.cec2_len.toNat - cec2Bs.length) ⋆
      array (t := i32) s.pi_val piVal ⋆
      region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat))
        (align8Nat (4 * s.I0.toNat) - 4 * s.I0.toNat) ⋆
      array (t := i32) s.remap1_latch r1Latch ⋆
      region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat))
        (align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat) ⋆
      region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat))
        (align8Nat (4 * s.L0.toNat) - 4 * s.L0.toNat) ⋆
      array (t := i32) s.out0 out0 ⋆
      region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat))
        (align8Nat (4 * s.O0.toNat) - 4 * s.O0.toNat) ⋆
      array (t := i32) s.lnxt1 lnxt1 ⋆
      region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat))
        (align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat) ⋆
      array (t := i32) s.out1 out1 ⋆
      region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat))
        (align8Nat (4 * s.O0.toNat) - 4 * s.O1.toNat) ⋆
      region (BitVec.ofNat 64 (s.work_ptr.toNat + align8Nat s.cec2_len.toNat +
        align8Nat (4 * s.I0.toNat) + align8Nat (4 * s.L1.toNat) +
        align8Nat (4 * s.L0.toNat) + align8Nat (4 * s.O0.toNat) +
        align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.O0.toNat)))
        (cx.toNat - (s.work_ptr.toNat + align8Nat s.cec2_len.toNat +
          align8Nat (4 * s.I0.toNat) + align8Nat (4 * s.L1.toNat) +
          align8Nat (4 * s.L0.toNat) + align8Nat (4 * s.O0.toNat) +
          align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.O0.toNat))) ⋆
      region (cx + BitVec.ofNat 64 fdCtxBytesNat)
        (s.work_ptr.toNat + s.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆ R
    refine fd_parse_latches_core Γ hPch hPnum cx isImpl m Q X s
      s.aig0_ptr s.aig0_len s.pos0 s.I0 s.L0 s.M0 s.lnxt0 hdr0 lnxt0 aig0Bs Rloop
      (fun _ => rfl) (fun h => absurd hIs h) (fun _ => rfl) (fun h => absurd hIs h)
      (fun _ => rfl) (fun h => absurd hIs h) (fun _ => rfl) (fun h => absurd hIs h)
      (fun _ => rfl) (fun h => absurd hIs h) (fun _ => rfl) (fun h => absurd hIs h)
      (fun _ => rfl) (fun h => absurd hIs h)
      hA0Len hNw0 (by have := s.aig0_len.isLt; omega) ⟨hM0Max, hM0Sum⟩ hI0 hL0 hM0 hL0Len
      (by have := s.L0.isLt; omega)
      (by dsimp only [Rloop]; rw [fdCtxMem_eq_At] at hm; framecalc using hm)
      ?_ ?_
    · intro lnxt' m' hlen hm'
      refine hQ false s lnxt' lnxt1 m' (fun h => by cases h) (fun _ => rfl) hlen hL1Len ?_
      dsimp only [Rloop] at hm'; unfold fdArenaMem; dsimp only; rw [fdCtxMem_eq_At]
      framecalc using hm'
    · intro pCur lnxt' accNxt accRst m' hlen harr hEnd hm'
      simp only [hIsB, ↓reduceIte] at hm' ⊢
      refine hQ true { s with pos0 := pCur } lnxt' lnxt1 m' ?_ (fun h => by cases h) hlen hL1Len ?_
      · intro _; exact ⟨accNxt, accRst, pCur.toNat, hEnd, by simp, harr, rfl⟩
      · dsimp only [Rloop] at hm'; unfold fdArenaMem; dsimp only; rw [fdCtxMem_eq_At]
        framecalc using hm'
  · have hIsB : (isImpl == 0#32) = false := beq_false_of_ne hIs
    simp only [hIsB, Bool.false_eq_true, ↓reduceIte] at hQ
    unfold fdArenaMem at hm
    dsimp only at hm
    let Rloop := bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.work_ptr cec2Bs ⋆
      region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length)
        (align8Nat s.cec2_len.toNat - cec2Bs.length) ⋆
      array (t := i32) s.pi_val piVal ⋆
      region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat))
        (align8Nat (4 * s.I0.toNat) - 4 * s.I0.toNat) ⋆
      array (t := i32) s.remap1_latch r1Latch ⋆
      region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat))
        (align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat) ⋆
      array (t := i32) s.lnxt0 lnxt0 ⋆
      region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat))
        (align8Nat (4 * s.L0.toNat) - 4 * s.L0.toNat) ⋆
      array (t := i32) s.out0 out0 ⋆
      region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat))
        (align8Nat (4 * s.O0.toNat) - 4 * s.O0.toNat) ⋆
      region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat))
        (align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat) ⋆
      array (t := i32) s.out1 out1 ⋆
      region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat))
        (align8Nat (4 * s.O0.toNat) - 4 * s.O1.toNat) ⋆
      region (BitVec.ofNat 64 (s.work_ptr.toNat + align8Nat s.cec2_len.toNat +
        align8Nat (4 * s.I0.toNat) + align8Nat (4 * s.L1.toNat) +
        align8Nat (4 * s.L0.toNat) + align8Nat (4 * s.O0.toNat) +
        align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.O0.toNat)))
        (cx.toNat - (s.work_ptr.toNat + align8Nat s.cec2_len.toNat +
          align8Nat (4 * s.I0.toNat) + align8Nat (4 * s.L1.toNat) +
          align8Nat (4 * s.L0.toNat) + align8Nat (4 * s.O0.toNat) +
          align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.O0.toNat))) ⋆
      region (cx + BitVec.ofNat 64 fdCtxBytesNat)
        (s.work_ptr.toNat + s.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆ R
    refine fd_parse_latches_core Γ hPch hPnum cx isImpl m Q X s
      s.aig1_ptr s.aig1_len s.pos1 s.I1 s.L1 s.M1 s.lnxt1 hdr1 lnxt1 aig1Bs Rloop
      (fun h => absurd h hIs) (fun _ => rfl) (fun h => absurd h hIs) (fun _ => rfl)
      (fun h => absurd h hIs) (fun _ => rfl) (fun h => absurd h hIs) (fun _ => rfl)
      (fun h => absurd h hIs) (fun _ => rfl) (fun h => absurd h hIs) (fun _ => rfl)
      (fun h => absurd h hIs) (fun _ => rfl)
      hA1Len hNw1 (by have := s.aig1_len.isLt; omega) ⟨hM1Max, hM1Sum⟩ hI1 hL1 hM1 hL1Len
      (by have := s.L1.isLt; omega)
      (by dsimp only [Rloop]; rw [fdCtxMem_eq_At] at hm; framecalc using hm)
      ?_ ?_
    · intro lnxt' m' hlen hm'
      refine hQ false s lnxt0 lnxt' m' (fun h => by cases h) (fun _ => rfl) hL0Len hlen ?_
      dsimp only [Rloop] at hm'; unfold fdArenaMem; dsimp only; rw [fdCtxMem_eq_At]
      framecalc using hm'
    · intro pCur lnxt' accNxt accRst m' hlen harr hEnd hm'
      simp only [hIsB, Bool.false_eq_true, ↓reduceIte] at hm' ⊢
      refine hQ true { s with pos1 := pCur } lnxt0 lnxt' m' ?_ (fun h => by cases h) hL0Len hlen ?_
      · intro _; exact ⟨accNxt, accRst, pCur.toNat, hEnd, by simp, harr, rfl⟩
      · dsimp only [Rloop] at hm'; unfold fdArenaMem; dsimp only; rw [fdCtxMem_eq_At]
        framecalc using hm'

end LeanQbe.T.Examples.Cec.FrontDoor.Proofs
