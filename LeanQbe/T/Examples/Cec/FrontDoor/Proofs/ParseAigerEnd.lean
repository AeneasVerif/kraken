/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Src.ParseAiger
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Header
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.ParseAiger
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proofs for AIGER Outputs & AND Gates (`Cec/FrontDoor/Proofs/ParseAigerEnd.lean`)

Proves `fd_parse_outs_wp` and `fd_emit_ands_wp` (`set_option framecalc.check true`, `<= std3`).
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

private theorem parseAigOutsAux_step {bs : List UInt8} {M rem pos pos1 pos2 : Nat}
    {acc : Array UInt32} {lit : UInt32}
    (hDec : parseDec bs pos = some (lit, pos1)) (hMax : lit.toNat ≤ 2 * M + 1)
    (hCh : parseCh bs pos1 10 = some pos2) :
    parseAigOutsAux bs M (rem + 1) pos acc =
      parseAigOutsAux bs M rem pos2 (acc.push lit) := by
  conv => lhs; unfold parseAigOutsAux
  have hN : ¬ 2 * M + 1 < lit.toNat := by omega
  simp only [hDec, hN, ↓reduceIte, hCh]

private theorem fd_parse_outs_core (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec)
    (cx : BitVec 64) (isImpl : BitVec 32) (m : Mem 64) (Q : Post [.bool]) (X : XPost)
    (s : FdCtxState) (bufPtr bufLen pos0 : BitVec 64) (vO vM : BitVec 32)
    (outPtr : BitVec 64) (hdr : AigerHdr) (outInit : List (BitVec 32))
    (bufBytes : List UInt8) (Rloop : Mem 64 → Prop)
    (hPtr0 : isImpl = 0#32 → bufPtr = s.aig0_ptr) (hPtr1 : isImpl ≠ 0#32 → bufPtr = s.aig1_ptr)
    (hLen0 : isImpl = 0#32 → bufLen = s.aig0_len) (hLen1 : isImpl ≠ 0#32 → bufLen = s.aig1_len)
    (hPos0 : isImpl = 0#32 → pos0 = s.pos0) (hPos1 : isImpl ≠ 0#32 → pos0 = s.pos1)
    (hO0 : isImpl = 0#32 → vO = s.O0) (hO1 : isImpl ≠ 0#32 → vO = s.O1)
    (hM0 : isImpl = 0#32 → vM = s.M0) (hM1 : isImpl ≠ 0#32 → vM = s.M1)
    (hOut0 : isImpl = 0#32 → outPtr = s.out0) (hOut1 : isImpl ≠ 0#32 → outPtr = s.out1)
    (hBufLen : bufLen.toNat = bufBytes.length)
    (hBufNoWrap : bufPtr.toNat + bufLen.toNat < 2 ^ 64)
    (hHdrProps : hdr.M ≤ aigerMaxM ∧ hdr.M = hdr.I + hdr.L + hdr.A)
    (hVO : vO.toNat = hdr.O) (hVM : vM.toNat = hdr.M)
    (hOutLen : outInit.length = hdr.O) (_hOutFit : outInit.length ≤ 2 ^ 61)
    (hmLoop :
      (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
        array (t := i32) outPtr outInit ⋆ Rloop) m)
    (hRetFalse :
      ∀ (out' : List (BitVec 32)) m', out'.length = hdr.O →
        (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
          array (t := i32) outPtr out' ⋆ Rloop) m' → Q (false, ()) m')
    (hRetTrue :
      ∀ (pCur : BitVec 64) (out' : List (BitVec 32)) (accOut : Array UInt32) m',
        out'.length = hdr.O → out' = accOut.toList.map UInt32.toBitVec →
        parseAigOutsAux bufBytes hdr.M hdr.O pos0.toNat #[] = some (accOut, pCur.toNat) →
        (Eq ((toFdCtx (if isImpl == 0#32 then { s with pos0 := pCur }
                        else { s with pos1 := pCur })).At cx) ⋆
          bytesMem bufPtr bufBytes ⋆ array (t := i32) outPtr out' ⋆ Rloop) m' →
        Q (true, ()) m') :
    Func.wp Γ fd_parse_outs_body (cx, isImpl, ()) m Q X := by
  have hTakeBuf : bufBytes.take bufLen.toNat = bufBytes := by rw [hBufLen, List.take_length]
  have hMaxM : hdr.M ≤ aigerMaxM := hHdrProps.1
  unfold aigerMaxM at hMaxM
  have hMaxLit : (2#32 * vM + 1#32).toNat = 2 * hdr.M + 1 := by c0_bv_omega [hVM, hMaxM]
  sym =>
    tactic =>
      refine wp_join_group (ts := [i64])
        (fun (b, ()) m' => b = bufPtr ∧
          (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
            array (t := i32) outPtr outInit ⋆ Rloop) m')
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
                array (t := i32) outPtr outInit ⋆ Rloop) m')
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
                    array (t := i32) outPtr outInit ⋆ Rloop) m')
                ?_ (fun _ _ => by
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact ⟨(hPos0 ‹_›).symm, hm2⟩
                    · ftactic => exact ⟨(hPos1 ‹_›).symm, hm2⟩)
              rintro _ ⟨pInit, ⟨⟩⟩ m3 ⟨hpI, hm3⟩; subst pInit
              sym =>
                tactic =>
                  refine wp_join_group (ts := [i32])
                    (fun (v, ()) m' => v = vO ∧
                      (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
                        array (t := i32) outPtr outInit ⋆ Rloop) m')
                    ?_ (fun _ _ => by
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact ⟨(hO0 ‹_›).symm, hm3⟩
                        · ftactic => exact ⟨(hO1 ‹_›).symm, hm3⟩)
                  rintro _ ⟨oInit, ⟨⟩⟩ m4 ⟨hoI, hm4⟩; subst oInit
                  sym =>
                    tactic =>
                      refine wp_join_group (ts := [i32])
                        (fun (v, ()) m' => v = vM ∧
                          (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
                            array (t := i32) outPtr outInit ⋆ Rloop) m')
                        ?_ (fun _ _ => by
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact ⟨(hM0 ‹_›).symm, hm4⟩
                            · ftactic => exact ⟨(hM1 ‹_›).symm, hm4⟩)
                      rintro _ ⟨mInit, ⟨⟩⟩ m5 ⟨hmI, hm5⟩; subst mInit
                      sym =>
                        tactic =>
                          refine wp_join_group (ts := [i64])
                            (fun (v, ()) m' => v = outPtr ∧
                              (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
                                array (t := i32) outPtr outInit ⋆ Rloop) m')
                            ?_ (fun _ _ => by
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact ⟨(hOut0 ‹_›).symm, hm5⟩
                                · ftactic => exact ⟨(hOut1 ‹_›).symm, hm5⟩)
                          rintro _ ⟨outInitPtr, ⟨⟩⟩ m6 ⟨houtI, hm6⟩; subst outInitPtr
                          sym =>
                            fsteps_nogrp
                            floop (pCur : BitVec 64) (j : BitVec 32) (_ok : Bool)
                                (_lit : BitVec 32)
                              ghost (curOut : List (BitVec 32)) (accOut : Array UInt32)
                              inv
                                (hJ : j.toNat ≤ hdr.O)
                                (hLen : curOut.length = hdr.O)
                                (hAcc : accOut.size = j.toNat)
                                (hPref : ∀ k, k < j.toNat →
                                  curOut.getD k 0#32 = (accOut.getD k 0).toBitVec)
                                (hParse :
                                  parseAigOutsAux bufBytes hdr.M hdr.O pos0.toNat #[] =
                                    parseAigOutsAux bufBytes hdr.M (hdr.O - j.toNat)
                                      pCur.toNat accOut)
                              mem (Eq ((toFdCtx s).At cx) ⋆ bytesMem bufPtr bufBytes ⋆
                                array (t := i32) outPtr curOut ⋆ Rloop)
                              decreasing (hdr.O - j.toNat)
                            · fsteps_nogrp
                              ftactic =>
                                refine ⟨(outInit, #[]), Nat.zero_le _, hOutLen, rfl,
                                  fun _ hk => absurd hk (Nat.not_lt_zero _), by simp, hm6⟩
                            · fsteps_nogrp
                              · fcall hPnum
                                fsteps_nogrp
                                · ftactic => apply hRetFalse curOut _ hLen; framecalc
                                · fcall hPch
                                  fsteps_nogrp
                                  · ftactic =>
                                      rename_i hJLtLt ok1 p1 lit1 hNumT hNumF hk1 hLitLe ok2 p2
                                        hChT hChF mStore outNew hOutEq hOutLenNew hmStore
                                      have hJLt : j.toNat < hdr.O := by
                                        have : j.toNat < vO.toNat := BitVec.lt_def.mp hJLtLt
                                        omega
                                      have hJCur : j.toNat < curOut.length := by omega
                                      have hJAdd : (j + 1).toNat = j.toNat + 1 := by
                                        have := vO.isLt; c0_bv_omega [hJLt, hVO]
                                      have hRem :
                                          hdr.O - j.toNat = (hdr.O - (j.toNat + 1)) + 1 := by
                                        omega
                                      have hDec : parseDec bufBytes pCur.toNat =
                                          some (UInt32.ofBitVec lit1, p1.toNat) := by
                                        simpa [hTakeBuf] using hNumT hk1
                                      have hLitMax :
                                          (UInt32.ofBitVec lit1).toNat ≤ 2 * hdr.M + 1 := by
                                        have : ¬ 2#32 * vM + 1#32 < lit1 := hLitLe
                                        rw [BitVec.lt_def, hMaxLit] at this
                                        exact Nat.le_of_not_lt this
                                      have hCh10 :
                                          parseCh bufBytes p1.toNat 10 = some p2.toNat := by
                                        simpa [hTakeBuf] using hChT hc
                                      have hPNext :
                                          parseAigOutsAux bufBytes hdr.M hdr.O pos0.toNat #[] =
                                            parseAigOutsAux bufBytes hdr.M (hdr.O - (j.toNat + 1))
                                              p2.toNat (accOut.push (UInt32.ofBitVec lit1)) := by
                                        rw [hParse, hRem]
                                        exact parseAigOutsAux_step hDec hLitMax hCh10
                                      refine ⟨(outNew, accOut.push (UInt32.ofBitVec lit1)),
                                        ⟨by rw [hJAdd]; omega,
                                          by rw [hOutEq]; simp [hLen],
                                          by simp [hAcc],
                                          fun k hk => by
                                            rw [hJAdd] at hk
                                            rw [hOutEq]
                                            exact latch_prefix_push (nxt := lit1) hJCur hAcc hPref k
                                              hk,
                                          by rw [hJAdd]; exact hPNext,
                                          by framecalc⟩,
                                        by rw [hJAdd]; omega⟩
                                  · ftactic => apply hRetFalse curOut _ hLen; framecalc
                                · ftactic => apply hRetFalse curOut _ hLen; framecalc
                              · ftactic =>
                                  refine wp_join_group (ts := [])
                                    (fun () m' =>
                                      (Eq ((toFdCtx (if isImpl == 0#32 then
                                          { s with pos0 := pCur } else
                                          { s with pos1 := pCur })).At cx) ⋆
                                        bytesMem bufPtr bufBytes ⋆
                                        array (t := i32) outPtr curOut ⋆ Rloop) m')
                                    ?_ ?_
                                  · rintro _ ⟨⟩ mEnd hmEnd
                                    have hJEq : j.toNat = hdr.O := by
                                      have : ¬ j.toNat < vO.toNat := by
                                        intro hlt; apply ‹¬ j < vO›; exact BitVec.lt_def.mpr hlt
                                      omega
                                    have hArr := list_eq_map_toBitVec_of_prefix hLen
                                      (by rw [hAcc, hJEq]) (by simpa [hJEq] using hPref)
                                    have hEnd :
                                        parseAigOutsAux bufBytes hdr.M hdr.O pos0.toNat #[] =
                                          some (accOut, pCur.toNat) := by
                                      rw [hParse, hJEq, Nat.sub_self]; rfl
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        exact hRetTrue pCur curOut accOut mEnd hLen hArr hEnd hmEnd
                                  · intro J hJ
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hEq : (if isImpl == 0#32 then
                                              { s with pos0 := pCur } else
                                              { s with pos1 := pCur }) =
                                              { s with pos0 := pCur } := by
                                            simp [‹isImpl = 0#32›]
                                          rw [hEq]; framecalc
                                      · ftactic =>
                                          have hEq : (if isImpl == 0#32 then
                                              { s with pos0 := pCur } else
                                              { s with pos1 := pCur }) =
                                              { s with pos1 := pCur } := by
                                            simp [beq_false_of_ne ‹isImpl ≠ 0#32›]
                                          rw [hEq]; framecalc

/-- WP soundness proof for `fd_parse_outs` against `fdParseOutsSpec`. -/
public theorem fd_parse_outs_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, fdParseOutsSpec xs m Q X → Func.wp Γ fd_parse_outs_body xs m Q X := by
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
    unfold fdArenaMem at hm; dsimp only at hm
    let Rloop := bytesMem s.aig1_ptr aig1Bs ⋆ bytesMem s.work_ptr cec2Bs ⋆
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
    refine fd_parse_outs_core Γ hPch hPnum cx isImpl m Q X s
      s.aig0_ptr s.aig0_len s.pos0 s.O0 s.M0 s.out0 hdr0 out0 aig0Bs Rloop
      (fun _ => rfl) (fun hNe => absurd hIs hNe) (fun _ => rfl) (fun hNe => absurd hIs hNe)
      (fun _ => rfl) (fun hNe => absurd hIs hNe) (fun _ => rfl) (fun hNe => absurd hIs hNe)
      (fun _ => rfl) (fun hNe => absurd hIs hNe) (fun _ => rfl) (fun hNe => absurd hIs hNe)
      hA0Len hNw0 ⟨hM0Max, hM0Sum⟩ hO0 hM0 hO0Len (by have := s.O0.isLt; omega)
      (by dsimp only [Rloop]; rw [fdCtxMem_eq_At] at hm; framecalc using hm) ?_ ?_
    · intro out' m' hlen hm'
      refine hQ false s out' out1 m' (fun h => by cases h) (fun _ => rfl) hlen hO1Len ?_
      dsimp only [Rloop] at hm'; unfold fdArenaMem; dsimp only; rw [fdCtxMem_eq_At]
      framecalc using hm'
    · intro pCur out' accOut m' hlen harr hEnd hm'
      refine hQ true { s with pos0 := pCur } out' out1 m' ?_ (fun h => by cases h) hlen hO1Len ?_
      · intro _; exact ⟨accOut, pCur.toNat, hEnd, by simp, harr, rfl⟩
      · dsimp only [Rloop] at hm'; unfold fdArenaMem; dsimp only; rw [fdCtxMem_eq_At]
        framecalc using hm'
  · have hIsB : (isImpl == 0#32) = false := beq_false_of_ne hIs
    simp only [hIsB, Bool.false_eq_true, ↓reduceIte] at hQ
    unfold fdArenaMem at hm; dsimp only at hm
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
      array (t := i32) s.lnxt1 lnxt1 ⋆
      region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat))
        (align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat) ⋆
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
    refine fd_parse_outs_core Γ hPch hPnum cx isImpl m Q X s
      s.aig1_ptr s.aig1_len s.pos1 s.O1 s.M1 s.out1 hdr1 out1 aig1Bs Rloop
      (fun hEq => absurd hEq hIs) (fun _ => rfl) (fun hEq => absurd hEq hIs) (fun _ => rfl)
      (fun hEq => absurd hEq hIs) (fun _ => rfl) (fun hEq => absurd hEq hIs) (fun _ => rfl)
      (fun hEq => absurd hEq hIs) (fun _ => rfl) (fun hEq => absurd hEq hIs) (fun _ => rfl)
      hA1Len hNw1 ⟨hM1Max, hM1Sum⟩ hO1 hM1 hO1Len (by have := s.O1.isLt; omega)
      (by dsimp only [Rloop]; rw [fdCtxMem_eq_At] at hm; framecalc using hm) ?_ ?_
    · intro out' m' hlen hm'
      refine hQ false s out0 out' m' (fun h => by cases h) (fun _ => rfl) hO0Len hlen ?_
      dsimp only [Rloop] at hm'; unfold fdArenaMem; dsimp only; rw [fdCtxMem_eq_At]
      framecalc using hm'
    · intro pCur out' accOut m' hlen harr hEnd hm'
      refine hQ true { s with pos1 := pCur } out0 out' m' ?_ (fun h => by cases h) hO0Len hlen ?_
      · intro _; exact ⟨accOut, pCur.toNat, hEnd, by simp, harr, rfl⟩
      · dsimp only [Rloop] at hm'; unfold fdArenaMem; dsimp only; rw [fdCtxMem_eq_At]
        framecalc using hm'

private theorem parseAigAndsAux_step {bs : List UInt8} {I L total j pos pos1 pos2 : Nat}
    {acc : Array (UInt32 × UInt32)} {d0 d1 : UInt32}
    (hj : j < total) (hv0 : parseVarint bs pos = some (d0, pos1))
    (hd0Ne : d0 ≠ 0) (hd0Le : d0.toNat ≤ 2 * (I + L + 1 + j))
    (hv1 : parseVarint bs pos1 = some (d1, pos2))
    (hd1Le : d1.toNat ≤ 2 * (I + L + 1 + j) - d0.toNat) :
    parseAigAndsAux bs I L total j pos acc =
      parseAigAndsAux bs I L total (j + 1) pos2
        (acc.push (UInt32.ofNat ((2 * (I + L + 1 + j) - d0.toNat) - d1.toNat),
          UInt32.ofNat (2 * (I + L + 1 + j) - d0.toNat))) := by
  conv => lhs; unfold parseAigAndsAux
  have hb0 : (d0 == 0 || decide (2 * (I + L + 1 + j) < d0.toNat)) = false := by
    have h1 : (d0 == 0) = false := beq_false_of_ne hd0Ne
    have h2 : decide (2 * (I + L + 1 + j) < d0.toNat) = false := decide_eq_false (by omega)
    simp [h1, h2]
  have hb1 : ¬ (2 * (I + L + 1 + j) - d0.toNat < d1.toNat) := by omega
  simp only [hj, ↓reduceIte, hv0, hb0, Bool.false_eq_true, hv1, hb1]

public theorem u32sLE_append (xs ys : List Nat) :
    u32sLE (xs ++ ys) = u32sLE xs ++ u32sLE ys := by
  simp [u32sLE]

public theorem u32LE_len4 (n : Nat) : (u32LE n).length = 4 := by
  simp [u32LE]

public theorem cec2_write_pair_props {curCec2 mid : List UInt8} {baseOff j total : Nat}
    (hj : j < total) (hLen : baseOff + 8 * total ≤ curCec2.length) (hMid : mid.length = 8) :
    let slotOff := baseOff + 8 * j
    let curCec2' := curCec2.take slotOff ++ mid ++ curCec2.drop (slotOff + 8)
    curCec2'.length = curCec2.length ∧
    curCec2'.take baseOff = curCec2.take baseOff ∧
    curCec2'.drop (baseOff + 8 * total) = curCec2.drop (baseOff + 8 * total) ∧
    (curCec2'.drop baseOff).take (8 * (j + 1)) =
      (curCec2.drop baseOff).take (8 * j) ++ mid := by
  intro slotOff curCec2'
  have hTakeSlot : (curCec2.take slotOff).length = slotOff := by
    rw [List.length_take]; omega
  have hDropLen : (curCec2.drop (slotOff + 8)).length = curCec2.length - (slotOff + 8) :=
    List.length_drop
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [curCec2', List.length_append, hTakeSlot, hMid, hDropLen]; omega
  · have h1 : curCec2'.take baseOff = (curCec2.take slotOff).take baseOff := by
      dsimp only [curCec2']
      rw [List.append_assoc, List.take_append_of_le_length (by omega)]
    rw [h1, List.take_take, Nat.min_eq_left (by omega)]
  · have hPrefLen : (curCec2.take slotOff ++ mid).length = slotOff + 8 := by
      simp [hTakeSlot, hMid]
    have hGe : slotOff + 8 ≤ baseOff + 8 * total := by omega
    dsimp only [curCec2']
    rw [List.drop_append]
    have hDropZero : List.drop (baseOff + 8 * total) (List.take slotOff curCec2 ++ mid) = [] := by
      rw [List.drop_eq_nil_iff, hPrefLen]; omega
    rw [hDropZero, List.nil_append, hPrefLen, List.drop_drop]
    congr 1; omega
  · have hTakeDecomp :
        curCec2.take slotOff =
          curCec2.take baseOff ++ (curCec2.drop baseOff).take (8 * j) := by
      have h1 := List.take_add (l := curCec2) (i := baseOff) (j := 8 * j)
      simpa [slotOff] using h1
    dsimp only [curCec2']
    rw [hTakeDecomp, List.append_assoc, List.append_assoc]
    have hLenBase : (curCec2.take baseOff).length = baseOff := by
      rw [List.length_take]; omega
    have hDropNil : List.drop baseOff (curCec2.take baseOff) = [] :=
      List.drop_eq_nil_of_le (Nat.le_of_eq hLenBase)
    rw [List.drop_append, hDropNil, hLenBase, Nat.sub_self, List.drop_zero,
      List.nil_append, ← List.append_assoc]
    have hLHS : ((curCec2.drop baseOff).take (8 * j) ++ mid).length = 8 * (j + 1) := by
      simp [List.length_take, hMid]; omega
    exact (List.take_append_of_le_length (Nat.le_of_eq hLHS.symm)).trans
      (List.take_of_length_le (Nat.le_of_eq hLHS))

public theorem cec2_slice_for_pair {workPtr dst : BitVec 64} {curCec2 : List UInt8}
    {baseOff j total : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hj : j < total) (hLen : baseOff + 8 * total ≤ curCec2.length)
    (hDst : dst = workPtr + BitVec.ofNat 64 (baseOff + 8 * j))
    (hm : (bytesMem workPtr curCec2 ⋆ R) m) :
    let slotOff := baseOff + 8 * j
    let mid0 := ((curCec2.drop slotOff).take 8).take 4
    let mid1 := ((curCec2.drop slotOff).take 8).drop 4
    mid0.length = 4 ∧ mid1.length = 4 ∧
    (bytesMem dst mid0 ⋆ bytesMem (dst + 4#64) mid1 ⋆
      (bytesMem workPtr (curCec2.take slotOff) ⋆
       bytesMem (workPtr + BitVec.ofNat 64 (slotOff + 8)) (curCec2.drop (slotOff + 8)) ⋆ R)) m := by
  intro slotOff mid0 mid1
  have hle : slotOff + 8 ≤ curCec2.length := by omega
  have hMidLen : ((curCec2.drop slotOff).take 8).length = 8 := by
    rw [List.length_take, List.length_drop]; omega
  refine ⟨by simp [mid0, hMidLen], by simp [mid1, hMidLen], ?_⟩
  rw [bytesMem_slice workPtr curCec2 hle,
    bytesMem_split (workPtr + BitVec.ofNat 64 slotOff) ((curCec2.drop slotOff).take 8)
      (off := 4) (by rw [hMidLen]; omega)] at hm
  have hPtr4 : workPtr + BitVec.ofNat 64 slotOff + BitVec.ofNat 64 4 = dst + 4#64 := by
    rw [hDst]
  have hSwap :
      bytesMem (workPtr + BitVec.ofNat 64 slotOff + BitVec.ofNat 64 4)
          (((curCec2.drop slotOff).take 8).drop 4) =
        bytesMem (dst + 4#64) mid1 := by
    rw [hPtr4]
  have hSwap0 :
      bytesMem (workPtr + BitVec.ofNat 64 slotOff) (((curCec2.drop slotOff).take 8).take 4) =
        bytesMem dst mid0 := by
    rw [← hDst]
  rw [hSwap, hSwap0] at hm
  framecalc using hm

public theorem cec2_rejoin_pair {workPtr dst : BitVec 64} {curCec2 : List UInt8}
    {baseOff j : Nat} {m1 m0 : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (hLen : baseOff + 8 * j + 8 ≤ curCec2.length)
    (hDst : dst = workPtr + BitVec.ofNat 64 (baseOff + 8 * j))
    (hm :
      (bytesMem dst (u32LE m1.toNat) ⋆ bytesMem (dst + 4#64) (u32LE m0.toNat) ⋆
        (bytesMem workPtr (curCec2.take (baseOff + 8 * j)) ⋆
         bytesMem (workPtr + BitVec.ofNat 64 (baseOff + 8 * j + 8))
           (curCec2.drop (baseOff + 8 * j + 8)) ⋆ R)) m) :
    (bytesMem workPtr
      (curCec2.take (baseOff + 8 * j) ++ (u32LE m1.toNat ++ u32LE m0.toNat) ++
        curCec2.drop (baseOff + 8 * j + 8)) ⋆ R) m := by
  have hMid8 : (u32LE m1.toNat ++ u32LE m0.toNat).length = 8 := by
    simp [u32LE_len4]
  have hJoin :
      (bytesMem dst (u32LE m1.toNat) ⋆ bytesMem (dst + 4#64) (u32LE m0.toNat)) =
      bytesMem (workPtr + BitVec.ofNat 64 (baseOff + 8 * j))
        (u32LE m1.toNat ++ u32LE m0.toNat) := by
    symm
    rw [bytesMem_append (workPtr + BitVec.ofNat 64 (baseOff + 8 * j))
      (u32LE m1.toNat) (u32LE m0.toNat), u32LE_len4, ← hDst]
  rw [← bytesMem_replace (a := workPtr) (bs := curCec2)
    (mid := u32LE m1.toNat ++ u32LE m0.toNat) (off := baseOff + 8 * j) (len := 8)
    hMid8 hLen]
  have hFrame :
      (bytesMem (workPtr + BitVec.ofNat 64 (baseOff + 8 * j))
          (u32LE m1.toNat ++ u32LE m0.toNat) ⋆
        (bytesMem workPtr (curCec2.take (baseOff + 8 * j)) ⋆
         bytesMem (workPtr + BitVec.ofNat 64 (baseOff + 8 * j + 8))
           (curCec2.drop (baseOff + 8 * j + 8)) ⋆ R)) m := by
    rw [← hJoin]; exact hm
  framecalc using hFrame

private theorem ands_iter_bv {vI vL j d0 d1 : BitVec 32} {I L M jNat : Nat}
    (hMaxM : M ≤ 0x03FFFFFE) (hVI : vI.toNat = I) (hVL : vL.toNat = L) (hj : j.toNat = jNat)
    (hIL : I + L + 1 + jNat ≤ M) (hd0Ne : d0 ≠ 0#32)
    (hd0LeNat : d0.toNat ≤ 2 * (I + L + 1 + jNat))
    (hd1LeNat : d1.toNat ≤ 2 * (I + L + 1 + jNat) - d0.toNat) :
    let r0Nat := 2 * (I + L + 1 + jNat) - d0.toNat
    let r1Nat := r0Nat - d1.toNat
    UInt32.ofBitVec d0 ≠ 0 ∧ r0Nat / 2 ≤ M ∧ r1Nat / 2 ≤ M ∧
    ((2 : BitVec 32) * (vI + vL + 1 + j) - d0) = BitVec.ofNat 32 r0Nat ∧
    ((2 : BitVec 32) * (vI + vL + 1 + j) - d0 - d1) = BitVec.ofNat 32 r1Nat := by
  intro r0Nat r1Nat
  have hd0U32Ne : UInt32.ofBitVec d0 ≠ 0 := fun h0 => hd0Ne (congrArg UInt32.toBitVec h0)
  have hr0Eq : (2 : BitVec 32) * (vI + vL + 1 + j) - d0 = BitVec.ofNat 32 r0Nat := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [r0Nat]; c0_bv_omega [hVI, hVL, hj, hMaxM, hIL, hd0LeNat]
  have hr1Eq : (2 : BitVec 32) * (vI + vL + 1 + j) - d0 - d1 = BitVec.ofNat 32 r1Nat := by
    apply BitVec.eq_of_toNat_eq
    dsimp only [r1Nat]; c0_bv_omega [hVI, hVL, hj, hMaxM, hIL, hd0LeNat, hd1LeNat]
  exact ⟨hd0U32Ne, by omega, by omega, hr0Eq, hr1Eq⟩

private theorem emit_next_eq {curCec2 : List UInt8} {accAnds : Array (UInt32 × UInt32)}
    {litMap : UInt32 → UInt32} {baseOff jNat r1Nat r0Nat : Nat} {m1v m0v : BitVec 32}
    (hEmit :
      (curCec2.drop baseOff).take (8 * jNat) =
        u32sLE ((accAnds.toList.map fun (r1, r0) => (litMap r1, litMap r0)).flatMap
          fun g => [g.1.toNat, g.2.toNat]))
    (hm1 : m1v = (litMap (UInt32.ofNat r1Nat)).toBitVec)
    (hm0 : m0v = (litMap (UInt32.ofNat r0Nat)).toBitVec)
    (hEm' :
      ((curCec2.take (baseOff + 8 * jNat) ++ (u32LE m1v.toNat ++ u32LE m0v.toNat) ++
          curCec2.drop (baseOff + 8 * jNat + 8)).drop baseOff).take (8 * (jNat + 1)) =
        (curCec2.drop baseOff).take (8 * jNat) ++ (u32LE m1v.toNat ++ u32LE m0v.toNat)) :
    ((curCec2.take (baseOff + 8 * jNat) ++ (u32LE m1v.toNat ++ u32LE m0v.toNat) ++
        curCec2.drop (baseOff + 8 * jNat + 8)).drop baseOff).take (8 * (jNat + 1)) =
      u32sLE (((accAnds.push (UInt32.ofNat r1Nat, UInt32.ofNat r0Nat)).toList.map
        fun (r1, r0) => (litMap r1, litMap r0)).flatMap fun g => [g.1.toNat, g.2.toNat]) := by
  rw [hEm', hEmit]
  simp only [Array.toList_push, List.map_append, List.map_singleton, List.flatMap_append,
    u32sLE, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, hm1, hm0, UInt32.toNat_toBitVec]

private theorem ands_d0_le {vI vL j d0 : BitVec 32} {I L M jNat : Nat}
    (hMaxM : M ≤ 0x03FFFFFE) (hVI : vI.toNat = I) (hVL : vL.toNat = L) (hj : j.toNat = jNat)
    (hIL : I + L + 1 + jNat ≤ M)
    (hd0Le : ¬ (BitVec.toNat (2 : BitVec 32) *
      ((vI.toNat + vL.toNat + BitVec.toNat (1 : BitVec 32) + j.toNat) % 2 ^ 32) % 2 ^ 32 <
      d0.toNat)) :
    d0.toNat ≤ 2 * (I + L + 1 + jNat) := by
  have h1 : BitVec.toNat (1 : BitVec 32) = 1 := rfl
  have h2 : BitVec.toNat (2 : BitVec 32) = 2 := rfl
  rw [h1, h2, hVI, hVL, hj, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hd0Le
  omega

private theorem ands_d1_le {vI vL j d0 d1 : BitVec 32} {I L M jNat : Nat}
    (hMaxM : M ≤ 0x03FFFFFE) (hVI : vI.toNat = I) (hVL : vL.toNat = L) (hj : j.toNat = jNat)
    (hIL : I + L + 1 + jNat ≤ M) (hd0LeNat : d0.toNat ≤ 2 * (I + L + 1 + jNat))
    (hc : ¬ ((2 ^ 32 - d0.toNat + BitVec.toNat (2 : BitVec 32) *
      ((vI.toNat + vL.toNat + BitVec.toNat (1 : BitVec 32) + j.toNat) % 2 ^ 32)) %
      2 ^ 32 < d1.toNat)) :
    d1.toNat ≤ 2 * (I + L + 1 + jNat) - d0.toNat := by
  have h1 : BitVec.toNat (1 : BitVec 32) = 1 := rfl
  have h2 : BitVec.toNat (2 : BitVec 32) = 2 := rfl
  have hInMod : (I + L + 1 + jNat) % 2 ^ 32 = I + L + 1 + jNat := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, hVI, hVL, hj, hInMod] at hc
  have hMod : (2 ^ 32 - d0.toNat + 2 * (I + L + 1 + jNat)) % 2 ^ 32 =
      2 * (I + L + 1 + jNat) - d0.toNat := by
    have hBd : 2 * (I + L + 1 + jNat) < 2 ^ 32 := by omega
    have : 2 ^ 32 - d0.toNat + 2 * (I + L + 1 + jNat) =
        2 ^ 32 + (2 * (I + L + 1 + jNat) - d0.toNat) := by omega
    rw [this, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hMod] at hc
  omega

private theorem ands_dst_eq {workPtr relOff : BitVec 64} {j : BitVec 32}
    {baseOff total cecLen : Nat}
    (hRel : relOff = BitVec.ofNat 64 (baseOff - 20))
    (h20 : 20 ≤ baseOff) (hFit : baseOff + 8 * total ≤ cecLen) (h64 : cecLen < 2 ^ 64)
    (hj : j.toNat < total) :
    workPtr + 20#64 + relOff + 8#64 * BitVec.setWidth 64 j =
      workPtr + BitVec.ofNat 64 (baseOff + 8 * j.toNat) := by
  rw [hRel]
  have := j.isLt
  c0_bv_omega [h20, hFit, h64, hj]

private theorem fd_emit_ands_gold (Γ : Env)
    (hWr32 : Γ.Has "fd_wr32" fdWr32Spec) (hPvar : Γ.Has "fd_pvarint" fdPvarintSpec)
    (hRG : Γ.Has "fd_remap_gold_lit" fdRemapGoldLitSpec)
    (cx : BitVec 64) (isImpl : BitVec 32) (hIs : isImpl = 0#32)
    (m : Mem 64) (Q : Post [.bool]) (X : XPost)
    (s : FdCtxState) (hdr0 : AigerHdr) (rm : RMap) (cec2Init aig0Bs : List UInt8)
    (Rinit Rloop : Mem 64 → Prop)
    (hRinit :
      Rinit = (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.work_ptr cec2Init ⋆
        array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
        array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆ Rloop))
    (hBufLen : s.aig0_len.toNat = aig0Bs.length)
    (hBufNw : s.aig0_ptr.toNat + s.aig0_len.toNat < 2 ^ 64)
    (hHdrProps : hdr0.M ≤ aigerMaxM ∧ hdr0.M = hdr0.I + hdr0.L + hdr0.A)
    (hM0Eq : hdr0.M = s.M0.toNat)
    (hVI : s.I0.toNat = hdr0.I) (hVL : s.L0.toNat = hdr0.L) (hVA : s.A0.toNat = hdr0.A)
    (hNPiM : s.n_pi_m.toNat = s.I0.toNat + s.L0.toNat + rm.nFree)
    (hMaxN : s.n_pi_m.toNat + 1 + (s.A0.toNat + s.A1.toNat) < fdCecMaxNodesNat)
    (_hRmapWf : rm.Wf s.I0.toNat s.L0.toNat s.L1.toNat)
    (hCecFit : 20 + 8 * hdr0.A ≤ cec2Init.length) (hCec64 : cec2Init.length < 2 ^ 64)
    (hmLoop : (fdCtxMem cx s ⋆ Rinit) m)
    (hRetFalse :
      ∀ (cec2' : List UInt8) m', cec2'.length = cec2Init.length →
        (fdCtxMem cx s ⋆ bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.work_ptr cec2' ⋆
          array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
          array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
          Rloop) m' → Q (false, ()) m')
    (hRetTrue :
      ∀ (pCur : BitVec 64) (cec2' : List UInt8) (accAnds : Array (UInt32 × UInt32)) m',
        cec2'.length = cec2Init.length →
        cec2'.take 20 = cec2Init.take 20 →
        cec2'.drop (20 + 8 * hdr0.A) = cec2Init.drop (20 + 8 * hdr0.A) →
        (cec2'.drop 20).take (8 * hdr0.A) =
          u32sLE ((accAnds.toList.map fun (r1, r0) =>
            (remapGoldLit s.I0.toNat s.L0.toNat s.n_pi_m.toNat rm.piConsts r1,
             remapGoldLit s.I0.toNat s.L0.toNat s.n_pi_m.toNat rm.piConsts r0)).flatMap
            fun g => [g.1.toNat, g.2.toNat]) →
        parseAigAndsAux aig0Bs hdr0.I hdr0.L hdr0.A 0 s.pos0.toNat #[] =
          some (accAnds, pCur.toNat) →
        (fdCtxMem cx { s with pos0 := pCur } ⋆ bytesMem s.aig0_ptr aig0Bs ⋆
          bytesMem s.work_ptr cec2' ⋆
          array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
          array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
          Rloop) m' →
        Q (true, ()) m') :
    Func.wp Γ fd_emit_ands_body (cx, isImpl, ()) m Q X := by
  have hTakeBuf : aig0Bs.take s.aig0_len.toNat = aig0Bs := by rw [hBufLen, List.take_length]
  have hMaxM : hdr0.M ≤ 0x03FFFFFE := hHdrProps.1
  have hSumM : hdr0.M = hdr0.I + hdr0.L + hdr0.A := hHdrProps.2
  have hmAt : (Eq ((toFdCtx s).At cx) ⋆ Rinit) m := by rw [← fdCtxMem_eq_At]; exact hmLoop
  have hGoldNodes : s.n_pi_m.toNat + 1 + s.A0.toNat < fdCecMaxNodesNat := by omega
  let litMap := remapGoldLit s.I0.toNat s.L0.toNat s.n_pi_m.toNat rm.piConsts
  sym =>
    tactic =>
      refine wp_join_group (ts := [i64])
        (fun (b, ()) m' => b = s.aig0_ptr ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
        ?_ (fun _ _ => by
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨rfl, hmAt⟩)
      rintro _ ⟨b, ⟨⟩⟩ m1 ⟨hb, hm1⟩; subst b
      sym =>
        tactic =>
          refine wp_join_group (ts := [i64])
            (fun (n, ()) m' => n = s.aig0_len ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
            ?_ (fun _ _ => by
              sym =>
                fsteps_nogrp
                ftactic => exact ⟨rfl, hm1⟩)
          rintro _ ⟨n, ⟨⟩⟩ m2 ⟨hn, hm2⟩; subst n
          sym =>
            tactic =>
              refine wp_join_group (ts := [i64])
                (fun (p, ()) m' => p = s.pos0 ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
                ?_ (fun _ _ => by
                  sym =>
                    fsteps_nogrp
                    ftactic => exact ⟨rfl, hm2⟩)
              rintro _ ⟨pInit, ⟨⟩⟩ m3 ⟨hpI, hm3⟩; subst pInit
              sym =>
                tactic =>
                  refine wp_join_group (ts := [i32])
                    (fun (v, ()) m' => v = s.I0 ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
                    ?_ (fun _ _ => by
                      sym =>
                        fsteps_nogrp
                        ftactic => exact ⟨rfl, hm3⟩)
                  rintro _ ⟨iInit, ⟨⟩⟩ m4 ⟨hiI, hm4⟩; subst iInit
                  sym =>
                    tactic =>
                      refine wp_join_group (ts := [i32])
                        (fun (v, ()) m' => v = s.L0 ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
                        ?_ (fun _ _ => by
                          sym =>
                            fsteps_nogrp
                            ftactic => exact ⟨rfl, hm4⟩)
                      rintro _ ⟨lInit, ⟨⟩⟩ m5 ⟨hlI, hm5⟩; subst lInit
                      sym =>
                        tactic =>
                          refine wp_join_group (ts := [i32])
                            (fun (v, ()) m' =>
                              v = s.A0 ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
                            ?_ (fun _ _ => by
                              sym =>
                                fsteps_nogrp
                                ftactic => exact ⟨rfl, hm5⟩)
                          rintro _ ⟨aInit, ⟨⟩⟩ m6 ⟨haI, hm6⟩; subst aInit
                          sym =>
                            fsteps_nogrp
                            tactic =>
                              refine wp_join_group (ts := [i64])
                                (fun (v, ()) m' =>
                                  v = 0#64 ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
                                ?_ (fun _ _ => by
                                  sym =>
                                    fsteps_nogrp
                                    ftactic => exact ⟨rfl, hm6⟩)
                              rintro _ ⟨relInit, ⟨⟩⟩ m7 ⟨hdbI, hm7⟩; subst relInit
                              rw [← fdCtxMem_eq_At, hRinit] at hm7
                              sym =>
                                fsteps_nogrp
                                floop (pCur : BitVec 64) (j : BitVec 32) (_ok : Bool)
                                    (_d0 : BitVec 32) (_d1 : BitVec 32)
                                  ghost (curCec2 : List UInt8) (accAnds : Array (UInt32 × UInt32))
                                  inv
                                    (hJ : j.toNat ≤ hdr0.A)
                                    (hCecLen' : curCec2.length = cec2Init.length)
                                    (hPrefPre : curCec2.take 20 = cec2Init.take 20)
                                    (hPrefPost :
                                      curCec2.drop (20 + 8 * hdr0.A) =
                                        cec2Init.drop (20 + 8 * hdr0.A))
                                    (hAcc : accAnds.size = j.toNat)
                                    (hEmit :
                                      (curCec2.drop 20).take (8 * j.toNat) =
                                        u32sLE ((accAnds.toList.map fun (r1, r0) =>
                                          (litMap r1, litMap r0)).flatMap
                                            fun g => [g.1.toNat, g.2.toNat]))
                                    (hParse :
                                      parseAigAndsAux aig0Bs hdr0.I hdr0.L hdr0.A 0
                                        s.pos0.toNat #[] =
                                        parseAigAndsAux aig0Bs hdr0.I hdr0.L hdr0.A j.toNat
                                          pCur.toNat accAnds)
                                  mem
                                    (fdCtxMem cx s ⋆ bytesMem s.aig0_ptr aig0Bs ⋆
                                      bytesMem s.work_ptr curCec2 ⋆
                                      array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
                                      array (t := i32) s.remap1_latch
                                        (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
                                      Rloop)
                                  decreasing (hdr0.A - j.toNat)
                                · fsteps_nogrp
                                  ftactic =>
                                    refine ⟨(cec2Init, #[]), Nat.zero_le _, rfl, rfl, rfl, rfl,
                                      by simp [u32sLE], by simp, ?_⟩
                                    framecalc using hm7
                                · fsteps_nogrp
                                  · fcall hPvar
                                    fsteps_nogrp
                                    · ftactic => exact hRetFalse curCec2 _ hCecLen' (by framecalc)
                                    · ftactic => exact hRetFalse curCec2 _ hCecLen' (by framecalc)
                                    · fcall hPvar
                                      fsteps_nogrp
                                      · ftactic => exact hRetFalse curCec2 _ hCecLen' (by framecalc)
                                      · tactic =>
                                          rename_i hJLtLt ok0 p1 d0 hV0T hV0F hok0 hd0Ne hd0Le
                                            ok1 p2 d1 hV1T hV1F hok1
                                          have hJLt : j.toNat < hdr0.A := by
                                            have : j.toNat < s.A0.toNat := BitVec.lt_def.mp hJLtLt
                                            omega
                                          have hJAdd : (j + 1).toNat = j.toNat + 1 := by
                                            have := s.A0.isLt; c0_bv_omega [hJLt, hVA]
                                          have hd0LeNat := ands_d0_le hMaxM hVI hVL rfl (by omega)
                                            hd0Le
                                          have hd1LeNat := ands_d1_le hMaxM hVI hVL rfl (by omega)
                                            hd0LeNat hc
                                          obtain ⟨hd0U32Ne, hr0Bd, hr1Bd, hr0EqBV, hr1EqBV⟩ :=
                                            ands_iter_bv hMaxM hVI hVL rfl (by omega) hd0Ne
                                              hd0LeNat hd1LeNat
                                          let r0Nat :=
                                            2 * (hdr0.I + hdr0.L + 1 + j.toNat) - d0.toNat
                                          let r1Nat := r0Nat - d1.toNat
                                          have hv0 : parseVarint aig0Bs pCur.toNat =
                                              some (UInt32.ofBitVec d0, p1.toNat) := by
                                            simpa [hTakeBuf] using hV0T hok0
                                          have hv1 : parseVarint aig0Bs p1.toNat =
                                              some (UInt32.ofBitVec d1, p2.toNat) := by
                                            simpa [hTakeBuf] using hV1T hok1
                                          have hPNext :
                                              parseAigAndsAux aig0Bs hdr0.I hdr0.L hdr0.A 0
                                                s.pos0.toNat #[] =
                                                parseAigAndsAux aig0Bs hdr0.I hdr0.L hdr0.A
                                                  (j.toNat + 1) p2.toNat
                                                  (accAnds.push (UInt32.ofNat r1Nat,
                                                    UInt32.ofNat r0Nat)) := by
                                            rw [hParse]
                                            exact parseAigAndsAux_step hJLt hv0 hd0U32Ne
                                              hd0LeNat hv1 hd1LeNat
                                          refine wp_join_group (ts := [i32])
                                            (fun (m1v, ()) m' =>
                                              m1v = (litMap (UInt32.ofNat r1Nat)).toBitVec ∧
                                                (fdCtxMem cx s ⋆ bytesMem s.aig0_ptr aig0Bs ⋆
                                                  bytesMem s.work_ptr curCec2 ⋆
                                                  array (t := i32) s.pi_val
                                                    (fdPiValList rm s.I0.toNat) ⋆
                                                  array (t := i32) s.remap1_latch
                                                    (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
                                                  Rloop) m')
                                            ?_ (fun _ _ => by
                                              sym =>
                                                fsteps_nogrp
                                                fcall hRG
                                                fsteps_nogrp
                                                ftactic =>
                                                  rw [hr1EqBV]
                                                  refine ⟨rfl, ?_⟩; framecalc)
                                          rintro _ ⟨m1v, ⟨⟩⟩ mA1 ⟨hm1Eq, hmA1⟩
                                          sym =>
                                            tactic =>
                                              refine wp_join_group (ts := [i32])
                                                (fun (m0v, ()) m' =>
                                                  m0v = (litMap (UInt32.ofNat r0Nat)).toBitVec ∧
                                                    (fdCtxMem cx s ⋆ bytesMem s.aig0_ptr aig0Bs ⋆
                                                      bytesMem s.work_ptr curCec2 ⋆
                                                      array (t := i32) s.pi_val
                                                        (fdPiValList rm s.I0.toNat) ⋆
                                                      array (t := i32) s.remap1_latch
                                                        (fdRemap1LatchList s.I0.toNat
                                                          s.L0.toNat rm) ⋆
                                                      Rloop) m')
                                                ?_ (fun _ _ => by
                                                  sym =>
                                                    fsteps_nogrp
                                                    fcall hRG
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      rw [hr0EqBV]
                                                      refine ⟨rfl, ?_⟩; framecalc)
                                              rintro _ ⟨m0v, ⟨⟩⟩ mA0 ⟨hm0Eq, hmA0⟩
                                              let dst := s.work_ptr + 20#64 + 0#64 +
                                                8#64 * BitVec.setWidth 64 j
                                              have hDstEq := ands_dst_eq (workPtr := s.work_ptr)
                                                (relOff := 0#64) (j := j) (baseOff := 20)
                                                (total := hdr0.A) (cecLen := cec2Init.length)
                                                rfl (Nat.le_refl _) hCecFit hCec64 hJLt
                                              have hSl := cec2_slice_for_pair (dst := dst)
                                                (R := fdCtxMem cx s ⋆ bytesMem s.aig0_ptr aig0Bs ⋆
                                                  array (t := i32) s.pi_val
                                                    (fdPiValList rm s.I0.toNat) ⋆
                                                  array (t := i32) s.remap1_latch
                                                    (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
                                                  Rloop)
                                                (m := mA0) hJLt
                                                (by omega : 20 + 8 * hdr0.A ≤ curCec2.length)
                                                hDstEq (by framecalc using hmA0)
                                              rcases hSl with ⟨hM0L, hM1L, hmSl⟩
                                              clear hmA0
                                              sym =>
                                                fsteps_nogrp
                                                fcall hWr32
                                                fsteps_nogrp
                                                fcall hWr32
                                                fsteps_nogrp
                                                ftactic =>
                                                  rename_i mPost
                                                  have hmBack := cec2_rejoin_pair (m := mPost)
                                                    (m1 := m1v) (m0 := m0v)
                                                    (R := fdCtxMem cx s ⋆
                                                      bytesMem s.aig0_ptr aig0Bs ⋆
                                                      array (t := i32) s.pi_val
                                                        (fdPiValList rm s.I0.toNat) ⋆
                                                      array (t := i32) s.remap1_latch
                                                        (fdRemap1LatchList s.I0.toNat
                                                          s.L0.toNat rm) ⋆
                                                      Rloop)
                                                    (by omega :
                                                      20 + 8 * j.toNat + 8 ≤ curCec2.length)
                                                    hDstEq (by framecalc using hm)
                                                  have hProps := cec2_write_pair_props
                                                    (mid := u32LE m1v.toNat ++ u32LE m0v.toNat)
                                                    hJLt (by omega :
                                                      20 + 8 * hdr0.A ≤ curCec2.length)
                                                    (by simp [u32LE_len4])
                                                  rcases hProps with
                                                    ⟨hL', hPre', hPost', hEm'⟩
                                                  have hEmitNext := emit_next_eq hEmit hm1Eq hm0Eq
                                                    hEm'
                                                  refine ⟨(_, accAnds.push (UInt32.ofNat r1Nat,
                                                    UInt32.ofNat r0Nat)),
                                                    ⟨by rw [hJAdd]; omega,
                                                     by rw [hL', hCecLen'],
                                                     by rw [hPre', hPrefPre],
                                                     by rw [hPost', hPrefPost],
                                                     by simp [hAcc],
                                                     by rw [hJAdd]; exact hEmitNext,
                                                     by rw [hJAdd]; exact hPNext,
                                                     ?_⟩,
                                                    by rw [hJAdd]; omega⟩
                                                  framecalc using hmBack
                                      · ftactic => exact hRetFalse curCec2 _ hCecLen' (by framecalc)
                                    · ftactic => exact hRetFalse curCec2 _ hCecLen' (by framecalc)
                                  · ftactic =>
                                      refine wp_join_group (ts := [])
                                        (fun () m' =>
                                          (fdCtxMem cx { s with pos0 := pCur } ⋆
                                            bytesMem s.aig0_ptr aig0Bs ⋆
                                            bytesMem s.work_ptr curCec2 ⋆
                                            array (t := i32) s.pi_val
                                              (fdPiValList rm s.I0.toNat) ⋆
                                            array (t := i32) s.remap1_latch
                                              (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
                                            Rloop) m')
                                        ?_ ?_
                                      · rintro _ ⟨⟩ mEnd hmEnd
                                        have hJEq : j.toNat = hdr0.A := by
                                          have : ¬ j.toNat < s.A0.toNat := by
                                            intro hlt; apply ‹¬ j < s.A0›
                                            exact BitVec.lt_def.mpr hlt
                                          omega
                                        have hEnd :
                                            parseAigAndsAux aig0Bs hdr0.I hdr0.L hdr0.A 0
                                              s.pos0.toNat #[] = some (accAnds, pCur.toNat) := by
                                          rw [hParse, hJEq]
                                          unfold parseAigAndsAux
                                          simp
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            exact hRetTrue pCur curCec2 accAnds mEnd hCecLen'
                                              hPrefPre hPrefPost (by simpa [hJEq] using hEmit)
                                              hEnd hmEnd
                                      · intro J hJ
                                        rw [fdCtxMem_eq_At] at hm
                                        sym =>
                                          fsteps_nogrp
                                          ftactic => rw [fdCtxMem_eq_At]; framecalc

private theorem fd_emit_ands_impl (Γ : Env)
    (hWr32 : Γ.Has "fd_wr32" fdWr32Spec) (hPvar : Γ.Has "fd_pvarint" fdPvarintSpec)
    (hRI : Γ.Has "fd_remap_impl_lit" fdRemapImplLitSpec)
    (cx : BitVec 64) (isImpl : BitVec 32) (hIs : isImpl ≠ 0#32)
    (m : Mem 64) (Q : Post [.bool]) (X : XPost)
    (s : FdCtxState) (hdr1 : AigerHdr) (rm : RMap) (cec2Init aig1Bs : List UInt8)
    (Rinit Rloop : Mem 64 → Prop)
    (hRinit :
      Rinit = (bytesMem s.aig1_ptr aig1Bs ⋆ bytesMem s.work_ptr cec2Init ⋆
        array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
        array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆ Rloop))
    (hBufLen : s.aig1_len.toNat = aig1Bs.length)
    (hBufNw : s.aig1_ptr.toNat + s.aig1_len.toNat < 2 ^ 64)
    (hHdrProps : hdr1.M ≤ aigerMaxM ∧ hdr1.M = hdr1.I + hdr1.L + hdr1.A)
    (hM1Eq : hdr1.M = s.M1.toNat)
    (hVI : s.I1.toNat = hdr1.I) (hVL : s.L1.toNat = hdr1.L) (hVA : s.A1.toNat = hdr1.A)
    (hI01 : s.I1 = s.I0)
    (hNPiM : s.n_pi_m.toNat = s.I0.toNat + s.L0.toNat + rm.nFree)
    (hMaxN : s.n_pi_m.toNat + 1 + (s.A0.toNat + s.A1.toNat) < fdCecMaxNodesNat)
    (hRmapWf : rm.Wf s.I0.toNat s.L0.toNat s.L1.toNat)
    (hCecFit : 20 + 8 * s.A0.toNat + 8 * hdr1.A ≤ cec2Init.length)
    (hCec64 : cec2Init.length < 2 ^ 64)
    (hmLoop : (fdCtxMem cx s ⋆ Rinit) m)
    (hRetFalse :
      ∀ (cec2' : List UInt8) m', cec2'.length = cec2Init.length →
        (fdCtxMem cx s ⋆ bytesMem s.aig1_ptr aig1Bs ⋆ bytesMem s.work_ptr cec2' ⋆
          array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
          array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
          Rloop) m' → Q (false, ()) m')
    (hRetTrue :
      ∀ (pCur : BitVec 64) (cec2' : List UInt8) (accAnds : Array (UInt32 × UInt32)) m',
        cec2'.length = cec2Init.length →
        cec2'.take (20 + 8 * s.A0.toNat) = cec2Init.take (20 + 8 * s.A0.toNat) →
        cec2'.drop (20 + 8 * s.A0.toNat + 8 * hdr1.A) =
          cec2Init.drop (20 + 8 * s.A0.toNat + 8 * hdr1.A) →
        (cec2'.drop (20 + 8 * s.A0.toNat)).take (8 * hdr1.A) =
          u32sLE ((accAnds.toList.map fun (r1, r0) =>
            (remapImplLit s.I0.toNat s.L0.toNat s.A0.toNat s.n_pi_m.toNat rm r1,
             remapImplLit s.I0.toNat s.L0.toNat s.A0.toNat s.n_pi_m.toNat rm r0)).flatMap
            fun g => [g.1.toNat, g.2.toNat]) →
        parseAigAndsAux aig1Bs hdr1.I hdr1.L hdr1.A 0 s.pos1.toNat #[] =
          some (accAnds, pCur.toNat) →
        (fdCtxMem cx { s with pos1 := pCur } ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
          bytesMem s.work_ptr cec2' ⋆
          array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
          array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
          Rloop) m' →
        Q (true, ()) m') :
    Func.wp Γ fd_emit_ands_body (cx, isImpl, ()) m Q X := by
  have hTakeBuf : aig1Bs.take s.aig1_len.toNat = aig1Bs := by rw [hBufLen, List.take_length]
  have hMaxM : hdr1.M ≤ 0x03FFFFFE := hHdrProps.1
  have hSumM : hdr1.M = hdr1.I + hdr1.L + hdr1.A := hHdrProps.2
  have hmAt : (Eq ((toFdCtx s).At cx) ⋆ Rinit) m := by rw [← fdCtxMem_eq_At]; exact hmLoop
  have hILSum : s.I0.toNat + s.L0.toNat ≤ s.n_pi_m.toNat := by omega
  let baseOff := 20 + 8 * s.A0.toNat
  let relOff := BitVec.ofNat 64 (8 * s.A0.toNat)
  have hRelOff : relOff = BitVec.ofNat 64 (baseOff - 20) := by simp [relOff, baseOff]
  let litMap := remapImplLit s.I0.toNat s.L0.toNat s.A0.toNat s.n_pi_m.toNat rm
  sym =>
    tactic =>
      refine wp_join_group (ts := [i64])
        (fun (b, ()) m' => b = s.aig1_ptr ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
        ?_ (fun _ _ => by
          sym =>
            fsteps_nogrp
            ftactic => exact ⟨rfl, hmAt⟩)
      rintro _ ⟨b, ⟨⟩⟩ m1 ⟨hb, hm1⟩; subst b
      sym =>
        tactic =>
          refine wp_join_group (ts := [i64])
            (fun (n, ()) m' => n = s.aig1_len ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
            ?_ (fun _ _ => by
              sym =>
                fsteps_nogrp
                ftactic => exact ⟨rfl, hm1⟩)
          rintro _ ⟨n, ⟨⟩⟩ m2 ⟨hn, hm2⟩; subst n
          sym =>
            tactic =>
              refine wp_join_group (ts := [i64])
                (fun (p, ()) m' => p = s.pos1 ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
                ?_ (fun _ _ => by
                  sym =>
                    fsteps_nogrp
                    ftactic => exact ⟨rfl, hm2⟩)
              rintro _ ⟨pInit, ⟨⟩⟩ m3 ⟨hpI, hm3⟩; subst pInit
              sym =>
                tactic =>
                  refine wp_join_group (ts := [i32])
                    (fun (v, ()) m' => v = s.I1 ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
                    ?_ (fun _ _ => by
                      sym =>
                        fsteps_nogrp
                        ftactic => exact ⟨rfl, hm3⟩)
                  rintro _ ⟨iInit, ⟨⟩⟩ m4 ⟨hiI, hm4⟩; subst iInit
                  sym =>
                    tactic =>
                      refine wp_join_group (ts := [i32])
                        (fun (v, ()) m' => v = s.L1 ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
                        ?_ (fun _ _ => by
                          sym =>
                            fsteps_nogrp
                            ftactic => exact ⟨rfl, hm4⟩)
                      rintro _ ⟨lInit, ⟨⟩⟩ m5 ⟨hlI, hm5⟩; subst lInit
                      sym =>
                        tactic =>
                          refine wp_join_group (ts := [i32])
                            (fun (v, ()) m' =>
                              v = s.A1 ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
                            ?_ (fun _ _ => by
                              sym =>
                                fsteps_nogrp
                                ftactic => exact ⟨rfl, hm5⟩)
                          rintro _ ⟨aInit, ⟨⟩⟩ m6 ⟨haI, hm6⟩; subst aInit
                          sym =>
                            fsteps_nogrp
                            tactic =>
                              refine wp_join_group (ts := [i64])
                                (fun (v, ()) m' =>
                                  v = relOff ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
                                ?_ (fun _ _ => by
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      refine ⟨?_, hm6⟩
                                      have := s.A0.isLt; dsimp only [relOff]; c0_bv_omega)
                              rintro _ ⟨relInit, ⟨⟩⟩ m7 ⟨hdbI, hm7⟩; subst relInit
                              rw [← fdCtxMem_eq_At, hRinit] at hm7
                              sym =>
                                fsteps_nogrp
                                floop (pCur : BitVec 64) (j : BitVec 32) (_ok : Bool)
                                    (_d0 : BitVec 32) (_d1 : BitVec 32)
                                  ghost (curCec2 : List UInt8) (accAnds : Array (UInt32 × UInt32))
                                  inv
                                    (hJ : j.toNat ≤ hdr1.A)
                                    (hCecLen' : curCec2.length = cec2Init.length)
                                    (hPrefPre : curCec2.take baseOff = cec2Init.take baseOff)
                                    (hPrefPost :
                                      curCec2.drop (baseOff + 8 * hdr1.A) =
                                        cec2Init.drop (baseOff + 8 * hdr1.A))
                                    (hAcc : accAnds.size = j.toNat)
                                    (hEmit :
                                      (curCec2.drop baseOff).take (8 * j.toNat) =
                                        u32sLE ((accAnds.toList.map fun (r1, r0) =>
                                          (litMap r1, litMap r0)).flatMap
                                            fun g => [g.1.toNat, g.2.toNat]))
                                    (hParse :
                                      parseAigAndsAux aig1Bs hdr1.I hdr1.L hdr1.A 0
                                        s.pos1.toNat #[] =
                                        parseAigAndsAux aig1Bs hdr1.I hdr1.L hdr1.A j.toNat
                                          pCur.toNat accAnds)
                                  mem
                                    (fdCtxMem cx s ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
                                      bytesMem s.work_ptr curCec2 ⋆
                                      array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
                                      array (t := i32) s.remap1_latch
                                        (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
                                      Rloop)
                                  decreasing (hdr1.A - j.toNat)
                                · fsteps_nogrp
                                  ftactic =>
                                    refine ⟨(cec2Init, #[]), Nat.zero_le _, rfl, rfl, rfl, rfl,
                                      by simp [u32sLE], by simp, ?_⟩
                                    framecalc using hm7
                                · fsteps_nogrp
                                  · fcall hPvar
                                    fsteps_nogrp
                                    · ftactic => exact hRetFalse curCec2 _ hCecLen' (by framecalc)
                                    · ftactic => exact hRetFalse curCec2 _ hCecLen' (by framecalc)
                                    · fcall hPvar
                                      fsteps_nogrp
                                      · ftactic => exact hRetFalse curCec2 _ hCecLen' (by framecalc)
                                      · tactic =>
                                          rename_i hJLtLt ok0 p1 d0 hV0T hV0F hok0 hd0Ne hd0Le
                                            ok1 p2 d1 hV1T hV1F hok1
                                          have hJLt : j.toNat < hdr1.A := by
                                            have : j.toNat < s.A1.toNat := BitVec.lt_def.mp hJLtLt
                                            omega
                                          have hJAdd : (j + 1).toNat = j.toNat + 1 := by
                                            have := s.A1.isLt; c0_bv_omega [hJLt, hVA]
                                          have hd0LeNat := ands_d0_le hMaxM hVI hVL rfl (by omega)
                                            hd0Le
                                          have hd1LeNat := ands_d1_le hMaxM hVI hVL rfl (by omega)
                                            hd0LeNat hc
                                          obtain ⟨hd0U32Ne, hr0Bd, hr1Bd, hr0EqBV, hr1EqBV⟩ :=
                                            ands_iter_bv hMaxM hVI hVL rfl (by omega) hd0Ne
                                              hd0LeNat hd1LeNat
                                          let r0Nat :=
                                            2 * (hdr1.I + hdr1.L + 1 + j.toNat) - d0.toNat
                                          let r1Nat := r0Nat - d1.toNat
                                          have hv0 : parseVarint aig1Bs pCur.toNat =
                                              some (UInt32.ofBitVec d0, p1.toNat) := by
                                            simpa [hTakeBuf] using hV0T hok0
                                          have hv1 : parseVarint aig1Bs p1.toNat =
                                              some (UInt32.ofBitVec d1, p2.toNat) := by
                                            simpa [hTakeBuf] using hV1T hok1
                                          have hPNext :
                                              parseAigAndsAux aig1Bs hdr1.I hdr1.L hdr1.A 0
                                                s.pos1.toNat #[] =
                                                parseAigAndsAux aig1Bs hdr1.I hdr1.L hdr1.A
                                                  (j.toNat + 1) p2.toNat
                                                  (accAnds.push (UInt32.ofNat r1Nat,
                                                    UInt32.ofNat r0Nat)) := by
                                            rw [hParse]
                                            exact parseAigAndsAux_step hJLt hv0 hd0U32Ne
                                              hd0LeNat hv1 hd1LeNat
                                          refine wp_join_group (ts := [i32])
                                            (fun (m1v, ()) m' =>
                                              m1v = (litMap (UInt32.ofNat r1Nat)).toBitVec ∧
                                                (fdCtxMem cx s ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
                                                  bytesMem s.work_ptr curCec2 ⋆
                                                  array (t := i32) s.pi_val
                                                    (fdPiValList rm s.I0.toNat) ⋆
                                                  array (t := i32) s.remap1_latch
                                                    (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
                                                  Rloop) m')
                                            ?_ (fun _ _ => by
                                              sym =>
                                                fsteps_nogrp
                                                fcall hRI
                                                fsteps_nogrp
                                                ftactic =>
                                                  rw [hr1EqBV]
                                                  refine ⟨rfl, ?_⟩; framecalc)
                                          rintro _ ⟨m1v, ⟨⟩⟩ mA1 ⟨hm1Eq, hmA1⟩
                                          sym =>
                                            tactic =>
                                              refine wp_join_group (ts := [i32])
                                                (fun (m0v, ()) m' =>
                                                  m0v = (litMap (UInt32.ofNat r0Nat)).toBitVec ∧
                                                    (fdCtxMem cx s ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
                                                      bytesMem s.work_ptr curCec2 ⋆
                                                      array (t := i32) s.pi_val
                                                        (fdPiValList rm s.I0.toNat) ⋆
                                                      array (t := i32) s.remap1_latch
                                                        (fdRemap1LatchList s.I0.toNat
                                                          s.L0.toNat rm) ⋆
                                                      Rloop) m')
                                                ?_ (fun _ _ => by
                                                  sym =>
                                                    fsteps_nogrp
                                                    fcall hRI
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      rw [hr0EqBV]
                                                      refine ⟨rfl, ?_⟩; framecalc)
                                              rintro _ ⟨m0v, ⟨⟩⟩ mA0 ⟨hm0Eq, hmA0⟩
                                              let dst := s.work_ptr + 20#64 + relOff +
                                                8#64 * BitVec.setWidth 64 j
                                              have hDstEq := ands_dst_eq (workPtr := s.work_ptr)
                                                (relOff := relOff) (j := j) (baseOff := baseOff)
                                                (total := hdr1.A) (cecLen := cec2Init.length)
                                                hRelOff (by omega) hCecFit hCec64 hJLt
                                              have hSl := cec2_slice_for_pair (dst := dst)
                                                (R := fdCtxMem cx s ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
                                                  array (t := i32) s.pi_val
                                                    (fdPiValList rm s.I0.toNat) ⋆
                                                  array (t := i32) s.remap1_latch
                                                    (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
                                                  Rloop)
                                                (m := mA0) hJLt
                                                (by omega : baseOff + 8 * hdr1.A ≤ curCec2.length)
                                                hDstEq (by framecalc using hmA0)
                                              rcases hSl with ⟨hM0L, hM1L, hmSl⟩
                                              clear hmA0
                                              sym =>
                                                fsteps_nogrp
                                                fcall hWr32
                                                fsteps_nogrp
                                                fcall hWr32
                                                fsteps_nogrp
                                                ftactic =>
                                                  rename_i mPost
                                                  have hmBack := cec2_rejoin_pair (m := mPost)
                                                    (m1 := m1v) (m0 := m0v)
                                                    (R := fdCtxMem cx s ⋆
                                                      bytesMem s.aig1_ptr aig1Bs ⋆
                                                      array (t := i32) s.pi_val
                                                        (fdPiValList rm s.I0.toNat) ⋆
                                                      array (t := i32) s.remap1_latch
                                                        (fdRemap1LatchList s.I0.toNat
                                                          s.L0.toNat rm) ⋆
                                                      Rloop)
                                                    (by omega :
                                                      baseOff + 8 * j.toNat + 8 ≤ curCec2.length)
                                                    hDstEq (by framecalc using hm)
                                                  have hProps := cec2_write_pair_props
                                                    (mid := u32LE m1v.toNat ++ u32LE m0v.toNat)
                                                    hJLt (by omega :
                                                      baseOff + 8 * hdr1.A ≤ curCec2.length)
                                                    (by simp [u32LE_len4])
                                                  rcases hProps with
                                                    ⟨hL', hPre', hPost', hEm'⟩
                                                  have hEmitNext := emit_next_eq hEmit hm1Eq hm0Eq
                                                    hEm'
                                                  refine ⟨(_, accAnds.push (UInt32.ofNat r1Nat,
                                                    UInt32.ofNat r0Nat)),
                                                    ⟨by rw [hJAdd]; omega,
                                                     by rw [hL', hCecLen'],
                                                     by rw [hPre', hPrefPre],
                                                     by rw [hPost', hPrefPost],
                                                     by simp [hAcc],
                                                     by rw [hJAdd]; exact hEmitNext,
                                                     by rw [hJAdd]; exact hPNext,
                                                     ?_⟩,
                                                    by rw [hJAdd]; omega⟩
                                                  framecalc using hmBack
                                      · ftactic => exact hRetFalse curCec2 _ hCecLen' (by framecalc)
                                    · ftactic => exact hRetFalse curCec2 _ hCecLen' (by framecalc)
                                  · ftactic =>
                                      refine wp_join_group (ts := [])
                                        (fun () m' =>
                                          (fdCtxMem cx { s with pos1 := pCur } ⋆
                                            bytesMem s.aig1_ptr aig1Bs ⋆
                                            bytesMem s.work_ptr curCec2 ⋆
                                            array (t := i32) s.pi_val
                                              (fdPiValList rm s.I0.toNat) ⋆
                                            array (t := i32) s.remap1_latch
                                              (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
                                            Rloop) m')
                                        ?_ ?_
                                      · rintro _ ⟨⟩ mEnd hmEnd
                                        have hJEq : j.toNat = hdr1.A := by
                                          have : ¬ j.toNat < s.A1.toNat := by
                                            intro hlt; apply ‹¬ j < s.A1›
                                            exact BitVec.lt_def.mpr hlt
                                          omega
                                        have hEnd :
                                            parseAigAndsAux aig1Bs hdr1.I hdr1.L hdr1.A 0
                                              s.pos1.toNat #[] = some (accAnds, pCur.toNat) := by
                                          rw [hParse, hJEq]
                                          unfold parseAigAndsAux
                                          simp
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            exact hRetTrue pCur curCec2 accAnds mEnd hCecLen'
                                              hPrefPre hPrefPost (by simpa [hJEq] using hEmit)
                                              hEnd hmEnd
                                      · intro J hJ
                                        rw [fdCtxMem_eq_At] at hm
                                        sym =>
                                          fsteps_nogrp
                                          ftactic => rw [fdCtxMem_eq_At]; framecalc

/-- WP soundness proof for `fd_emit_ands` against `fdEmitAndsSpec`. -/
public theorem fd_emit_ands_wp (Γ : Env)
    (hWr32 : Γ.Has "fd_wr32" fdWr32Spec) (hPvar : Γ.Has "fd_pvarint" fdPvarintSpec)
    (hRG : Γ.Has "fd_remap_gold_lit" fdRemapGoldLitSpec)
    (hRI : Γ.Has "fd_remap_impl_lit" fdRemapImplLitSpec) :
    ∀ xs m Q X, fdEmitAndsSpec xs m Q X → Func.wp Γ fd_emit_ands_body xs m Q X := by
  rintro ⟨cx, isImpl, ⟨⟩⟩ m Q X
    ⟨s, aig0Bs, aig1Bs, rmapBs, cec2Bs, lnxt0, out0, lnxt1, out1, hdr0, hdr1, rm, R,
      hInit, hm, hQ⟩
  rcases hInit with
    ⟨⟨_, hHdr0⟩, ⟨_, hHdr1⟩, hRmap, hIEq, hOEq, _hOBd, hM0, hI0, hL0, hO0, hA0,
     hM1, hI1, hL1, hO1, hA1, _hNF, _hNM, _hNP, hNPiM, hNGM, hNOM, _hNOBd, hMaxN,
     hCecLen, hCecBs, hPiLen, hR1Len, _hL0Len, _hO0Len, _hL1Len, _hO1Len, hLay⟩
  rcases parseAigerHdr_props hHdr0 with ⟨hM0Max, hM0Sum⟩
  rcases parseAigerHdr_props hHdr1 with ⟨hM1Max, hM1Sum⟩
  rcases hLay with ⟨hA0Len, hA1Len, _, _, _, hNw0, hNw1, _⟩
  have hRmWf := parseRMap_wf hRmap
  have hNPiM' : s.n_pi_m.toNat = s.I0.toNat + s.L0.toNat + rm.nFree := by omega
  have hMaxN' : s.n_pi_m.toNat + 1 + (s.A0.toNat + s.A1.toNat) < fdCecMaxNodesNat := by omega
  have hRmWf' : rm.Wf s.I0.toNat s.L0.toNat s.L1.toNat := by simpa [hI0, hL0, hL1] using hRmWf
  have hCec64 : cec2Bs.length < 2 ^ 64 := by rw [hCecBs]; exact s.cec2_len.isLt
  have hCecMin : 20 + 8 * (hdr0.A + hdr1.A) ≤ cec2Bs.length := by
    have hOnz : 1 ≤ s.n_out_m.toNat := by
      rw [hNOM]; split <;> omega
    omega
  unfold fdArenaMem at hm; dsimp only at hm
  by_cases hIs : isImpl = 0#32
  · have hIsB : (isImpl == 0#32) = true := by simp [hIs]
    simp only [hIsB, ↓reduceIte] at hQ
    let Rloop := bytesMem s.aig1_ptr aig1Bs ⋆
      region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length)
        (align8Nat s.cec2_len.toNat - cec2Bs.length) ⋆
      region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat))
        (align8Nat (4 * s.I0.toNat) - 4 * s.I0.toNat) ⋆
      region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat))
        (align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat) ⋆
      array (t := i32) s.lnxt0 lnxt0 ⋆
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
    let Rinit := bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.work_ptr cec2Bs ⋆
      array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
      array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆ Rloop
    refine fd_emit_ands_gold Γ hWr32 hPvar hRG cx isImpl hIs m Q X s hdr0 rm cec2Bs aig0Bs
      Rinit Rloop rfl hA0Len hNw0 ⟨hM0Max, hM0Sum⟩ hM0.symm hI0 hL0 hA0
      hNPiM' hMaxN' hRmWf' (by omega) hCec64
      (by dsimp only [Rinit, Rloop]; framecalc using hm) ?_ ?_
    · intro cec2' m' hlen hm'
      refine hQ false s cec2' m' hlen (fun h => by cases h) (fun _ => rfl) ?_
      dsimp only [Rloop] at hm'; unfold fdArenaMem; dsimp only; framecalc using hm'
    · intro pCur cec2' accAnds m' hlen hPre hPost hEm hEnd hm'
      refine hQ true { s with pos0 := pCur } cec2' m' hlen ?_ (fun h => by cases h) ?_
      · intro _; refine ⟨accAnds, pCur.toNat, hEnd, by simp, hPre, ?_, hPost⟩
        simpa [hI0, hL0] using hEm
      · dsimp only [Rloop] at hm'; unfold fdArenaMem; dsimp only; framecalc using hm'
  · have hIsB : (isImpl == 0#32) = false := beq_false_of_ne hIs
    simp only [hIsB, Bool.false_eq_true, ↓reduceIte] at hQ
    let Rloop := bytesMem s.aig0_ptr aig0Bs ⋆
      region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length)
        (align8Nat s.cec2_len.toNat - cec2Bs.length) ⋆
      region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat))
        (align8Nat (4 * s.I0.toNat) - 4 * s.I0.toNat) ⋆
      region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat))
        (align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat) ⋆
      array (t := i32) s.lnxt0 lnxt0 ⋆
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
    let Rinit := bytesMem s.aig1_ptr aig1Bs ⋆ bytesMem s.work_ptr cec2Bs ⋆
      array (t := i32) s.pi_val (fdPiValList rm s.I0.toNat) ⋆
      array (t := i32) s.remap1_latch (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆ Rloop
    have hI01 : s.I1 = s.I0 := BitVec.eq_of_toNat_eq (by omega)
    refine fd_emit_ands_impl Γ hWr32 hPvar hRI cx isImpl hIs m Q X s hdr1 rm cec2Bs aig1Bs
      Rinit Rloop rfl hA1Len hNw1 ⟨hM1Max, hM1Sum⟩ hM1.symm hI1 hL1 hA1 hI01
      hNPiM' hMaxN' hRmWf' (by omega) hCec64
      (by dsimp only [Rinit, Rloop]; framecalc using hm) ?_ ?_
    · intro cec2' m' hlen hm'
      refine hQ false s cec2' m' hlen (fun h => by cases h) (fun _ => rfl) ?_
      dsimp only [Rloop] at hm'; unfold fdArenaMem; dsimp only; framecalc using hm'
    · intro pCur cec2' accAnds m' hlen hPre hPost hEm hEnd hm'
      refine hQ true { s with pos1 := pCur } cec2' m' hlen ?_ (fun h => by cases h) ?_
      · intro _
        refine ⟨accAnds, pCur.toNat, hEnd, by simp, ?_, ?_, ?_⟩
        · simpa [hA0] using hPre
        · simpa [hI0, hL0, hA0] using hEm
        · simpa [hA0, Nat.mul_add, Nat.add_assoc] using hPost
      · dsimp only [Rloop] at hm'; unfold fdArenaMem; dsimp only; framecalc using hm'

end LeanQbe.T.Examples.Cec.FrontDoor.Proofs
