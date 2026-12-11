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
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proofs for AIGER Outputs & AND Gates (`Cec/FrontDoor/Proofs/ParseAigerEnd.lean`)

Proves `fd_parse_outs_wp` and `fd_emit_ands_wp` (`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Cec.FrontDoor.Proofs

open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Src
open LeanQbe.T.Examples.Cec.FrontDoor.Src.ParseAiger
open LeanQbe.T.Examples.Cec.FrontDoor.Spec

private theorem bv32_add1_toNat {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1).toNat = x.toNat + 1 := by
  change (x + 1#32).toNat = x.toNat + 1
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt h

private theorem bv32_two_mul_plus1_toNat {v : BitVec 32} (h : 2 * v.toNat + 1 < 2 ^ 32) :
    (2#32 * v + 1#32).toNat = 2 * v.toNat + 1 := by
  have hv : 2#32 * v + 1#32 = BitVec.ofNat 32 (2 * v.toNat + 1) := by
    simp [BitVec.ofNat_add, BitVec.ofNat_mul]
  rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem bv64_setWidth32_eq_ofNat (j : BitVec 32) :
    BitVec.setWidth 64 j = BitVec.ofNat 64 j.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := j.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem parseAigOutsAux_step {bs : List UInt8} {M rem pos pos1 pos2 : Nat}
    {acc : Array UInt32} {lit : UInt32}
    (hDec : parseDec bs pos = some (lit, pos1)) (hMax : lit.toNat ≤ 2 * M + 1)
    (hCh : parseCh bs pos1 10 = some pos2) :
    parseAigOutsAux bs M (rem + 1) pos acc =
      parseAigOutsAux bs M rem pos2 (acc.push lit) := by
  conv => lhs; unfold parseAigOutsAux
  have hN : ¬ 2 * M + 1 < lit.toNat := by omega
  simp only [hDec, hN, ↓reduceIte, hCh]

private theorem nat_sub_add1_lt {a b : Nat} (h : a < b) : b - (a + 1) < b - a := by omega

private theorem nat_sub_eq_succ {a b : Nat} (h : a < b) : b - a = (b - (a + 1)) + 1 := by omega

private theorem fd_ands_j_le {m i l a j : Nat} (hSum : m = i + l + a) (hj : j < a) :
    i + l + 1 + j ≤ m := by omega

private theorem fd_pair_end_le {b j n len : Nat} (hj : j < n) (h : b + 8 * n ≤ len) :
    b + 8 * j + 8 ≤ len := by omega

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
  have hMaxLit : (2#32 * vM + 1#32).toNat = 2 * hdr.M + 1 := by
    rw [← hVM]; exact bv32_two_mul_plus1_toNat (by omega)
  unfold Func.wp fd_parse_outs_body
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
                                      have hJLt : j.toNat < hdr.O :=
                                        hVO ▸ BitVec.lt_def.mp hJLtLt
                                      have hJCur : j.toNat < curOut.length := hLen.symm ▸ hJLt
                                      have hJAdd : (j + 1).toNat = j.toNat + 1 :=
                                        bv32_add1_toNat (Nat.lt_of_le_of_lt
                                          (hVO ▸ hJLt) vO.isLt)
                                      have hRem :
                                          hdr.O - j.toNat = (hdr.O - (j.toNat + 1)) + 1 :=
                                        nat_sub_eq_succ hJLt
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
                                        ⟨by rw [hJAdd]; exact Nat.succ_le_of_lt hJLt,
                                          by rw [hOutEq]; simp [hLen],
                                          by rw [Array.size_push, hAcc, hJAdd],
                                          fun k hk => by
                                            rw [hJAdd] at hk
                                            rw [hOutEq]
                                            exact latch_prefix_push (nxt := lit1) hJCur hAcc hPref
                                              k hk,
                                          by rw [hJAdd]; exact hPNext,
                                          by framecalc⟩,
                                        by rw [hJAdd]; exact nat_sub_add1_lt hJLt⟩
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
                                    have hJEq : j.toNat = hdr.O :=
                                      Nat.le_antisymm hJ (Nat.le_of_not_lt
                                        (hVO ▸ fun hlt => ‹¬ j < vO› (BitVec.lt_def.mpr hlt)))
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

private theorem sep_pull (Q P R : Mem 64 → Prop) : P ⋆ (Q ⋆ R) = Q ⋆ (P ⋆ R) := by
  rw [← Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm P Q, Std.ExtHashMap.sep_assoc]

private theorem fdArenaMem_frame_out0 (s : FdCtxState) (cx : BitVec 64)
    (aig0Bs aig1Bs cec2Bs : List UInt8)
    (piVal r1Latch lnxt0 _out0 lnxt1 out1 : List (BitVec 32)) (R : Mem 64 → Prop) :
    ∃ Rloop,
      (∀ (s' : FdCtxState) (out0' : List (BitVec 32)),
        s'.work_ptr = s.work_ptr → s'.work_cap = s.work_cap → s'.cec2_len = s.cec2_len →
        s'.pi_val = s.pi_val → s'.remap1_latch = s.remap1_latch →
        s'.lnxt0 = s.lnxt0 → s'.out0 = s.out0 → s'.lnxt1 = s.lnxt1 → s'.out1 = s.out1 →
        s'.I0 = s.I0 → s'.L0 = s.L0 → s'.O0 = s.O0 → s'.L1 = s.L1 → s'.O1 = s.O1 →
        (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
          fdArenaMem s' cx cec2Bs piVal r1Latch lnxt0 out0' lnxt1 out1 ⋆ R) =
        (Eq ((toFdCtx s').At cx) ⋆ bytesMem s.aig0_ptr aig0Bs ⋆
          array (t := i32) s.out0 out0' ⋆ Rloop)) := by
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let scrEnd := s.work_ptr.toNat + off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  refine ⟨bytesMem s.aig1_ptr aig1Bs ⋆ bytesMem s.work_ptr cec2Bs ⋆
    region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length) (off - cec2Bs.length) ⋆
    array (t := i32) s.pi_val piVal ⋆
    region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
    array (t := i32) s.remap1_latch r1Latch ⋆
    region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.lnxt0 lnxt0 ⋆
    region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
    region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
    array (t := i32) s.lnxt1 lnxt1 ⋆
    region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.out1 out1 ⋆
    region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
    region (BitVec.ofNat 64 scrEnd) (cx.toNat - scrEnd) ⋆
    region (cx + BitVec.ofNat 64 fdCtxBytesNat)
      (s.work_ptr.toNat + s.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆ R, ?_⟩
  intro s' out0' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  unfold fdArenaMem; dsimp only [off, szPi, szR1, szL0, szO0, scrEnd]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, fdCtxMem_eq_At]
  simp only [Std.ExtHashMap.sep_assoc]
  simp only [sep_pull (array (t := i32) s.out0 out0')]
  simp only [sep_pull (bytesMem s.aig0_ptr aig0Bs)]
  simp only [sep_pull (Eq ((toFdCtx s').At cx))]

private theorem fdArenaMem_frame_out1 (s : FdCtxState) (cx : BitVec 64)
    (aig0Bs aig1Bs cec2Bs : List UInt8)
    (piVal r1Latch lnxt0 out0 lnxt1 _out1 : List (BitVec 32)) (R : Mem 64 → Prop) :
    ∃ Rloop,
      (∀ (s' : FdCtxState) (out1' : List (BitVec 32)),
        s'.work_ptr = s.work_ptr → s'.work_cap = s.work_cap → s'.cec2_len = s.cec2_len →
        s'.pi_val = s.pi_val → s'.remap1_latch = s.remap1_latch →
        s'.lnxt0 = s.lnxt0 → s'.out0 = s.out0 → s'.lnxt1 = s.lnxt1 → s'.out1 = s.out1 →
        s'.I0 = s.I0 → s'.L0 = s.L0 → s'.O0 = s.O0 → s'.L1 = s.L1 → s'.O1 = s.O1 →
        (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
          fdArenaMem s' cx cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1' ⋆ R) =
        (Eq ((toFdCtx s').At cx) ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
          array (t := i32) s.out1 out1' ⋆ Rloop)) := by
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let scrEnd := s.work_ptr.toNat + off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  refine ⟨bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.work_ptr cec2Bs ⋆
    region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length) (off - cec2Bs.length) ⋆
    array (t := i32) s.pi_val piVal ⋆
    region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
    array (t := i32) s.remap1_latch r1Latch ⋆
    region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.lnxt0 lnxt0 ⋆
    region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
    array (t := i32) s.out0 out0 ⋆
    region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
    array (t := i32) s.lnxt1 lnxt1 ⋆
    region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
    region (BitVec.ofNat 64 scrEnd) (cx.toNat - scrEnd) ⋆
    region (cx + BitVec.ofNat 64 fdCtxBytesNat)
      (s.work_ptr.toNat + s.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆ R, ?_⟩
  intro s' out1' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  unfold fdArenaMem; dsimp only [off, szPi, szR1, szL0, szO0, scrEnd]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, fdCtxMem_eq_At]
  simp only [Std.ExtHashMap.sep_assoc]
  simp only [sep_pull (array (t := i32) s.out1 out1')]
  simp only [sep_pull (bytesMem s.aig1_ptr aig1Bs)]
  simp only [sep_pull (Eq ((toFdCtx s').At cx))]

/-- Base WP soundness proof for `fd_parse_outs` over `FdInitBase`. -/
private theorem fd_parse_outs_base_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, fdParseOutsSpecOf (fun h => h) FdInitBase xs m Q X →
      Func.wp Γ fd_parse_outs_body xs m Q X := by
  rintro ⟨cx, isImpl, ⟨⟩⟩ m Q X
    ⟨s, aig0Bs, aig1Bs, rmapBs, cec2Bs, piVal, r1Latch, lnxt0, out0, lnxt1, out1, hdr0, hdr1, rm,
      R, hInit, hm, hQ⟩
  rcases hInit with ⟨⟨hM0Max, hM0Sum⟩, ⟨hM1Max, hM1Sum⟩, t⟩
  have hM0 : s.M0.toNat = hdr0.M := t.2.2.2.2.1
  have hO0 : s.O0.toNat = hdr0.O := t.2.2.2.2.2.2.2.1
  have hM1 : s.M1.toNat = hdr1.M := t.2.2.2.2.2.2.2.2.2.1
  have hO1 : s.O1.toNat = hdr1.O := t.2.2.2.2.2.2.2.2.2.2.2.2.1
  have tBuf := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hO0Len : out0.length = hdr0.O := tBuf.2.2.2.2.1
  have hO1Len : out1.length = hdr1.O := tBuf.2.2.2.2.2.2.1
  have hLay := tBuf.2.2.2.2.2.2.2
  have hA0Len := hLay.1
  have hA1Len := hLay.2.1
  have hNw0 := hLay.2.2.2.2.2.1
  have hNw1 := hLay.2.2.2.2.2.2.1
  by_cases hIs : isImpl = 0#32
  · have hIsB : (isImpl == 0#32) = true := by simp [hIs]
    simp only [hIsB, ↓reduceIte] at hQ
    obtain ⟨Rloop, hFr⟩ := fdArenaMem_frame_out0 s cx aig0Bs aig1Bs cec2Bs
      piVal r1Latch lnxt0 out0 lnxt1 out1 R
    have hFr0 := hFr s out0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine fd_parse_outs_core Γ hPch hPnum cx isImpl m Q X s
      s.aig0_ptr s.aig0_len s.pos0 s.O0 s.M0 s.out0 hdr0 out0 aig0Bs Rloop
      (fun _ => rfl) (fun hNe => absurd hIs hNe) (fun _ => rfl) (fun hNe => absurd hIs hNe)
      (fun _ => rfl) (fun hNe => absurd hIs hNe) (fun _ => rfl) (fun hNe => absurd hIs hNe)
      (fun _ => rfl) (fun hNe => absurd hIs hNe) (fun _ => rfl) (fun hNe => absurd hIs hNe)
      hA0Len hNw0 ⟨hM0Max, hM0Sum⟩ hO0 hM0 hO0Len
      (Nat.le_of_lt (Nat.lt_trans (hO0Len.trans hO0.symm ▸ s.O0.isLt) (by decide)))
      (hFr0 ▸ hm) ?_ ?_
    · intro out' m' hlen hm'
      refine hQ false s out' out1 m' (fun h => by cases h) (fun _ => rfl) hlen hO1Len ?_
      exact (hFr s out' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).symm ▸ hm'
    · intro pCur out' accOut m' hlen harr hEnd hm'
      simp only [hIsB, ↓reduceIte] at hm'
      obtain ⟨s1, hs1⟩ : ∃ s1, s1 = { s with pos0 := pCur } := ⟨_, rfl⟩
      rw [← hs1] at hm'
      refine hQ true s1 out' out1 m'
        (fun _ => ⟨accOut, pCur.toNat, hEnd, by rw [hs1]; simp [BitVec.ofNat_toNat], harr, rfl⟩)
        (fun h => by cases h) hlen hO1Len ?_
      exact (hFr s1 out' (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)
        (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)
        (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)).symm ▸ hm'
  · have hIsB : (isImpl == 0#32) = false := beq_false_of_ne hIs
    simp only [hIsB, Bool.false_eq_true, ↓reduceIte] at hQ
    obtain ⟨Rloop, hFr⟩ := fdArenaMem_frame_out1 s cx aig0Bs aig1Bs cec2Bs
      piVal r1Latch lnxt0 out0 lnxt1 out1 R
    have hFr0 := hFr s out1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine fd_parse_outs_core Γ hPch hPnum cx isImpl m Q X s
      s.aig1_ptr s.aig1_len s.pos1 s.O1 s.M1 s.out1 hdr1 out1 aig1Bs Rloop
      (fun hEq => absurd hEq hIs) (fun _ => rfl) (fun hEq => absurd hEq hIs) (fun _ => rfl)
      (fun hEq => absurd hEq hIs) (fun _ => rfl) (fun hEq => absurd hEq hIs) (fun _ => rfl)
      (fun hEq => absurd hEq hIs) (fun _ => rfl) (fun hEq => absurd hEq hIs) (fun _ => rfl)
      hA1Len hNw1 ⟨hM1Max, hM1Sum⟩ hO1 hM1 hO1Len
      (Nat.le_of_lt (Nat.lt_trans (hO1Len.trans hO1.symm ▸ s.O1.isLt) (by decide)))
      (hFr0 ▸ hm) ?_ ?_
    · intro out' m' hlen hm'
      refine hQ false s out0 out' m' (fun h => by cases h) (fun _ => rfl) hO0Len hlen ?_
      exact (hFr s out' rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).symm ▸ hm'
    · intro pCur out' accOut m' hlen harr hEnd hm'
      simp only [hIsB, Bool.false_eq_true, ↓reduceIte] at hm'
      obtain ⟨s1, hs1⟩ : ∃ s1, s1 = { s with pos1 := pCur } := ⟨_, rfl⟩
      rw [← hs1] at hm'
      refine hQ true s1 out0 out' m'
        (fun _ => ⟨accOut, pCur.toNat, hEnd, by rw [hs1]; simp [BitVec.ofNat_toNat], harr, rfl⟩)
        (fun h => by cases h) hO0Len hlen ?_
      exact (hFr s1 out' (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)
        (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)
        (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)).symm ▸ hm'

/-- Header-parametric WP soundness for `fd_parse_outs` (`v07` and `v19`). -/
public theorem fd_parse_outs_wp_of {Hdr : Type} (toHdr : Hdr → AigerHdr)
    (initOk : FdInitOkPred Hdr)
    (hToBase : ∀ {s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm},
      initOk s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm →
      FdInitBase s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 (toHdr h0) (toHdr h1) rm)
    (Γ : Env) (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, fdParseOutsSpecOf toHdr initOk xs m Q X →
      Func.wp Γ fd_parse_outs_body xs m Q X := by
  rintro ⟨cx, isImpl, ⟨⟩⟩ m Q X
    ⟨s, a0, a1, rmBs, cec2, pv, r1, l0, o0, l1, o1, h0, h1, rm, R, hInit, hm, hQ⟩
  exact fd_parse_outs_base_wp Γ hPch hPnum (cx, isImpl, ()) m Q X
    ⟨s, a0, a1, rmBs, cec2, pv, r1, l0, o0, l1, o1, toHdr h0, toHdr h1, rm, R,
      hToBase hInit, hm, hQ⟩

/-- WP soundness proof for `fd_parse_outs` against `fdParseOutsSpec`. -/
public theorem fd_parse_outs_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, fdParseOutsSpec xs m Q X → Func.wp Γ fd_parse_outs_body xs m Q X :=
  fd_parse_outs_wp_of (fun h => h) FdInitOk fdInitOk_to_base Γ hPch hPnum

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

private theorem ands_iter_bv {vI vL j d0 d1 : BitVec 32} {I L M jNat : Nat}
    (_hMaxM : M ≤ 0x03FFFFFE) (hVI : vI.toNat = I) (hVL : vL.toNat = L) (hj : j.toNat = jNat)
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
  have hLhsEq : (2 : BitVec 32) * (vI + vL + 1 + j) = BitVec.ofNat 32 (2 * (I + L + 1 + jNat)) := by
    rw [← hVI, ← hVL, ← hj]
    change 2#32 * (vI + vL + 1#32 + j) = _
    simp [BitVec.ofNat_mul, BitVec.ofNat_add]
  have hLhsToNat : (BitVec.ofNat 32 (2 * (I + L + 1 + jNat))).toNat = 2 * (I + L + 1 + jNat) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hr0Eq : (2 : BitVec 32) * (vI + vL + 1 + j) - d0 = BitVec.ofNat 32 r0Nat := by
    apply BitVec.eq_of_toNat_eq
    rw [hLhsEq, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hLhsToNat]; exact hd0LeNat)),
      hLhsToNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [r0Nat]; omega)]
  have hr1Eq : (2 : BitVec 32) * (vI + vL + 1 + j) - d0 - d1 = BitVec.ofNat 32 r1Nat := by
    apply BitVec.eq_of_toNat_eq
    have hr0ToNat : (BitVec.ofNat 32 r0Nat).toNat = r0Nat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [r0Nat]; omega)]
    rw [hr0Eq, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hr0ToNat]; exact hd1LeNat)),
      hr0ToNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [r1Nat, r0Nat]; omega)]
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
    (h20 : 20 ≤ baseOff) (_hFit : baseOff + 8 * total ≤ cecLen) (_h64 : cecLen < 2 ^ 64)
    (_hj : j.toNat < total) :
    workPtr + 20#64 + relOff + 8#64 * BitVec.setWidth 64 j =
      workPtr + BitVec.ofNat 64 (baseOff + 8 * j.toNat) := by
  rw [hRel, bv64_setWidth32_eq_ofNat j]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 2; omega

private theorem wp_load_work_ptr (Γ : Env) {Q : Post [.bool]} {X : XPost}
    {cx : BitVec 64} {s : FdCtxState} {Rinit : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((toFdCtx s).At cx) ⋆ Rinit) m)
    {k : Tup Val [i64] → Expr Val Cont [.bool]}
    (hk : wp Γ Q X (k (s.work_ptr + 20#64, ())) m) :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var cx, Arg.imm 64, ()) }
        fun p =>
        Expr.load i64 (Arg.var p.1) fun w =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var w, Arg.imm 20, ()) }
            k) m := by
  sym =>
    fsteps_nogrp
    ftactic => exact hk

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
  have hGoldNodes : s.n_pi_m.toNat + 1 + s.A0.toNat < fdCecMaxNodesNat :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right _ _) _) hMaxN
  have hILSum : s.I0.toNat + s.L0.toNat ≤ s.n_pi_m.toNat := by
    rw [hNPiM]; exact Nat.le_add_right _ _
  have hM0Sum' : s.M0.toNat = s.I0.toNat + s.L0.toNat + s.A0.toNat := by
    rw [← hM0Eq, hVI, hVL, hVA]; exact hSumM
  obtain ⟨litMap, hLitDef⟩ :
      ∃ lm, lm = remapGoldLit s.I0.toNat s.L0.toNat s.n_pi_m.toNat rm.piConsts := ⟨_, rfl⟩
  unfold Func.wp fd_emit_ands_body
  refine wp_join_group (ts := [i64])
    (fun (b, ()) m' => b = s.aig0_ptr ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨rfl, hmAt⟩)
  rintro _ ⟨b, ⟨⟩⟩ m1 ⟨hb, hm1⟩; subst b
  refine wp_join_group (ts := [i64])
    (fun (n, ()) m' => n = s.aig0_len ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨rfl, hm1⟩)
  rintro _ ⟨n, ⟨⟩⟩ m2 ⟨hn, hm2⟩; subst n
  refine wp_join_group (ts := [i64])
    (fun (p, ()) m' => p = s.pos0 ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨rfl, hm2⟩)
  rintro _ ⟨pInit, ⟨⟩⟩ m3 ⟨hpI, hm3⟩; subst pInit
  refine wp_join_group (ts := [i32])
    (fun (v, ()) m' => v = s.I0 ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨rfl, hm3⟩)
  rintro _ ⟨iInit, ⟨⟩⟩ m4 ⟨hiI, hm4⟩; subst iInit
  refine wp_join_group (ts := [i32])
    (fun (v, ()) m' => v = s.L0 ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨rfl, hm4⟩)
  rintro _ ⟨lInit, ⟨⟩⟩ m5 ⟨hlI, hm5⟩; subst lInit
  refine wp_join_group (ts := [i32])
    (fun (v, ()) m' => v = s.A0 ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨rfl, hm5⟩)
  rintro _ ⟨aInit, ⟨⟩⟩ m6 ⟨haI, hm6⟩; subst aInit; dsimp only [Blocks.get]
  refine wp_load_work_ptr Γ hm6 ?_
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
                                          have hJLt : j.toNat < hdr0.A :=
                                            hVA ▸ BitVec.lt_def.mp hJLtLt
                                          have hJAdd : (j + 1).toNat = j.toNat + 1 :=
                                            bv32_add1_toNat (Nat.lt_of_le_of_lt
                                              (BitVec.lt_def.mp hJLtLt) s.A0.isLt)
                                          have hJLeM := fd_ands_j_le hSumM hJLt
                                          have hd0LeNat := ands_d0_le hMaxM hVI hVL rfl hJLeM
                                            hd0Le
                                          have hd1LeNat := ands_d1_le hMaxM hVI hVL rfl hJLeM
                                            hd0LeNat hc
                                          obtain ⟨hd0U32Ne, hr0Bd, hr1Bd, hr0EqBV, hr1EqBV⟩ :=
                                            ands_iter_bv hMaxM hVI hVL rfl hJLeM hd0Ne
                                              hd0LeNat hd1LeNat
                                          obtain ⟨r0Nat, hr0Def⟩ : ∃ r0, r0 =
                                              2 * (hdr0.I + hdr0.L + 1 + j.toNat) - d0.toNat :=
                                            ⟨_, rfl⟩
                                          obtain ⟨r1Nat, hr1Def⟩ : ∃ r1, r1 = r0Nat - d1.toNat :=
                                            ⟨_, rfl⟩
                                          rw [← hr0Def] at hr0Bd hr1Bd hr0EqBV hr1EqBV
                                          rw [← hr1Def] at hr1Bd hr1EqBV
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
                                            have hStep := parseAigAndsAux_step (acc := accAnds)
                                              hJLt hv0 hd0U32Ne hd0LeNat hv1 hd1LeNat
                                            rw [hr1Def, hr0Def]; exact hStep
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
                                                  rw [hLitDef, hr1EqBV]
                                                  refine ⟨rfl, ?_⟩; framecalc)
                                          rintro _ ⟨m1v, ⟨⟩⟩ mA1 ⟨hm1Eq, hmA1⟩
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
                                                  rw [hLitDef, hr0EqBV]
                                                  refine ⟨rfl, ?_⟩; framecalc)
                                          rintro _ ⟨m0v, ⟨⟩⟩ mA0 ⟨hm0Eq, hmA0⟩
                                          have hCurFit : 20 + 8 * hdr0.A ≤ curCec2.length :=
                                            hCecLen'.symm ▸ hCecFit
                                          have hDstEq := ands_dst_eq (workPtr := s.work_ptr)
                                            (relOff := 0#64) (j := j) (baseOff := 20)
                                            (total := hdr0.A) (cecLen := cec2Init.length)
                                            rfl (Nat.le_refl _) hCecFit hCec64 hJLt
                                          obtain ⟨hM0L, hM1L, hmSl⟩ := cec2_slice_for_pair
                                            (R := fdCtxMem cx s ⋆ bytesMem s.aig0_ptr aig0Bs ⋆
                                              array (t := i32) s.pi_val
                                                (fdPiValList rm s.I0.toNat) ⋆
                                              array (t := i32) s.remap1_latch
                                                (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
                                              Rloop)
                                            (m := mA0) hJLt hCurFit hDstEq
                                            (by framecalc using hmA0)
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
                                                (fd_pair_end_le hJLt hCurFit)
                                                hDstEq (by framecalc using hm)
                                              obtain ⟨hL', hPre', hPost', hEm'⟩ :=
                                                cec2_write_pair_props
                                                  (mid := u32LE m1v.toNat ++ u32LE m0v.toNat)
                                                  hJLt hCurFit (by simp [u32LE_len4])
                                              have hEmitNext := emit_next_eq hEmit hm1Eq hm0Eq
                                                hEm'
                                              refine ⟨(_, accAnds.push (UInt32.ofNat r1Nat,
                                                UInt32.ofNat r0Nat)),
                                                ⟨by rw [hJAdd]; exact Nat.succ_le_of_lt hJLt,
                                                 by rw [hL', hCecLen'],
                                                 by rw [hPre', hPrefPre],
                                                 by rw [hPost', hPrefPost],
                                                 by rw [Array.size_push, hAcc, hJAdd],
                                                 by rw [hJAdd]; exact hEmitNext,
                                                 by rw [hJAdd]; exact hPNext,
                                                 ?_⟩,
                                                by rw [hJAdd]; exact nat_sub_add1_lt hJLt⟩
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
                                        have hJEq : j.toNat = hdr0.A :=
                                          Nat.le_antisymm hJ (Nat.le_of_not_lt
                                            (hVA ▸ fun hlt => ‹¬ j < s.A0› (BitVec.lt_def.mpr hlt)))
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
                                              hPrefPre hPrefPost
                                              (by rw [hLitDef] at hEmit; simpa [hJEq] using hEmit)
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
  have hILSum : s.I0.toNat + s.L0.toNat ≤ s.n_pi_m.toNat := by
    rw [hNPiM]; exact Nat.le_add_right _ _
  have hM1Sum' : s.M1.toNat = s.I0.toNat + s.L1.toNat + s.A1.toNat := by
    rw [← hM1Eq, ← hI01, hVI, hVL, hVA]; exact hSumM
  obtain ⟨baseOff, hBaseDef⟩ : ∃ bo, bo = 20 + 8 * s.A0.toNat := ⟨_, rfl⟩
  have h20LeBase : 20 ≤ baseOff := by rw [hBaseDef]; exact Nat.le_add_right 20 _
  have hCecBaseFit : baseOff + 8 * hdr1.A ≤ cec2Init.length := by
    rw [hBaseDef]; exact hCecFit
  obtain ⟨relOff, hRelDef⟩ : ∃ ro, ro = BitVec.ofNat 64 (8 * s.A0.toNat) := ⟨_, rfl⟩
  have hRelOff : relOff = BitVec.ofNat 64 (baseOff - 20) := by
    rw [hRelDef, hBaseDef, Nat.add_sub_cancel_left]
  obtain ⟨litMap, hLitDef⟩ :
      ∃ lm, lm = remapImplLit s.I0.toNat s.L0.toNat s.A0.toNat s.n_pi_m.toNat rm := ⟨_, rfl⟩
  unfold Func.wp fd_emit_ands_body
  refine wp_join_group (ts := [i64])
    (fun (b, ()) m' => b = s.aig1_ptr ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨rfl, hmAt⟩)
  rintro _ ⟨b, ⟨⟩⟩ m1 ⟨hb, hm1⟩; subst b
  refine wp_join_group (ts := [i64])
    (fun (n, ()) m' => n = s.aig1_len ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨rfl, hm1⟩)
  rintro _ ⟨n, ⟨⟩⟩ m2 ⟨hn, hm2⟩; subst n
  refine wp_join_group (ts := [i64])
    (fun (p, ()) m' => p = s.pos1 ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨rfl, hm2⟩)
  rintro _ ⟨pInit, ⟨⟩⟩ m3 ⟨hpI, hm3⟩; subst pInit
  refine wp_join_group (ts := [i32])
    (fun (v, ()) m' => v = s.I1 ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨rfl, hm3⟩)
  rintro _ ⟨iInit, ⟨⟩⟩ m4 ⟨hiI, hm4⟩; subst iInit
  refine wp_join_group (ts := [i32])
    (fun (v, ()) m' => v = s.L1 ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨rfl, hm4⟩)
  rintro _ ⟨lInit, ⟨⟩⟩ m5 ⟨hlI, hm5⟩; subst lInit
  refine wp_join_group (ts := [i32])
    (fun (v, ()) m' => v = s.A1 ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic => exact ⟨rfl, hm5⟩)
  rintro _ ⟨aInit, ⟨⟩⟩ m6 ⟨haI, hm6⟩; subst aInit; dsimp only [Blocks.get]
  refine wp_load_work_ptr Γ hm6 ?_
  refine wp_join_group (ts := [i64])
    (fun (v, ()) m' =>
      v = relOff ∧ (Eq ((toFdCtx s).At cx) ⋆ Rinit) m')
    ?_ (fun _ _ => by
      sym =>
        fsteps_nogrp
        ftactic =>
          refine ⟨?_, hm6⟩
          rw [hRelDef, bv64_setWidth32_eq_ofNat s.A0]
          simp [BitVec.ofNat_mul])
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
                                          have hJLt : j.toNat < hdr1.A :=
                                            hVA ▸ BitVec.lt_def.mp hJLtLt
                                          have hJAdd : (j + 1).toNat = j.toNat + 1 :=
                                            bv32_add1_toNat (Nat.lt_of_le_of_lt
                                              (BitVec.lt_def.mp hJLtLt) s.A1.isLt)
                                          have hJLeM := fd_ands_j_le hSumM hJLt
                                          have hd0LeNat := ands_d0_le hMaxM hVI hVL rfl hJLeM
                                            hd0Le
                                          have hd1LeNat := ands_d1_le hMaxM hVI hVL rfl hJLeM
                                            hd0LeNat hc
                                          obtain ⟨hd0U32Ne, hr0Bd, hr1Bd, hr0EqBV, hr1EqBV⟩ :=
                                            ands_iter_bv hMaxM hVI hVL rfl hJLeM hd0Ne
                                              hd0LeNat hd1LeNat
                                          obtain ⟨r0Nat, hr0Def⟩ : ∃ r0, r0 =
                                              2 * (hdr1.I + hdr1.L + 1 + j.toNat) - d0.toNat :=
                                            ⟨_, rfl⟩
                                          obtain ⟨r1Nat, hr1Def⟩ : ∃ r1, r1 = r0Nat - d1.toNat :=
                                            ⟨_, rfl⟩
                                          rw [← hr0Def] at hr0Bd hr1Bd hr0EqBV hr1EqBV
                                          rw [← hr1Def] at hr1Bd hr1EqBV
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
                                            have hStep := parseAigAndsAux_step (acc := accAnds)
                                              hJLt hv0 hd0U32Ne hd0LeNat hv1 hd1LeNat
                                            rw [hr1Def, hr0Def]; exact hStep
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
                                                  rw [hLitDef, hr1EqBV]
                                                  refine ⟨rfl, ?_⟩; framecalc)
                                          rintro _ ⟨m1v, ⟨⟩⟩ mA1 ⟨hm1Eq, hmA1⟩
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
                                                  rw [hLitDef, hr0EqBV]
                                                  refine ⟨rfl, ?_⟩; framecalc)
                                          rintro _ ⟨m0v, ⟨⟩⟩ mA0 ⟨hm0Eq, hmA0⟩
                                          have hCurFit : baseOff + 8 * hdr1.A ≤ curCec2.length :=
                                            hCecLen'.symm ▸ hCecBaseFit
                                          have hDstEq := ands_dst_eq (workPtr := s.work_ptr)
                                            (relOff := relOff) (j := j) (baseOff := baseOff)
                                            (total := hdr1.A) (cecLen := cec2Init.length)
                                            hRelOff h20LeBase hCecBaseFit hCec64 hJLt
                                          obtain ⟨hM0L, hM1L, hmSl⟩ := cec2_slice_for_pair
                                            (R := fdCtxMem cx s ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
                                              array (t := i32) s.pi_val
                                                (fdPiValList rm s.I0.toNat) ⋆
                                              array (t := i32) s.remap1_latch
                                                (fdRemap1LatchList s.I0.toNat s.L0.toNat rm) ⋆
                                              Rloop)
                                            (m := mA0) hJLt hCurFit hDstEq
                                            (by framecalc using hmA0)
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
                                                (fd_pair_end_le hJLt hCurFit)
                                                hDstEq (by framecalc using hm)
                                              obtain ⟨hL', hPre', hPost', hEm'⟩ :=
                                                cec2_write_pair_props
                                                  (mid := u32LE m1v.toNat ++ u32LE m0v.toNat)
                                                  hJLt hCurFit (by simp [u32LE_len4])
                                              have hEmitNext := emit_next_eq hEmit hm1Eq hm0Eq
                                                hEm'
                                              refine ⟨(_, accAnds.push (UInt32.ofNat r1Nat,
                                                UInt32.ofNat r0Nat)),
                                                ⟨by rw [hJAdd]; exact Nat.succ_le_of_lt hJLt,
                                                 by rw [hL', hCecLen'],
                                                 by rw [hPre', hPrefPre],
                                                 by rw [hPost', hPrefPost],
                                                 by rw [Array.size_push, hAcc, hJAdd],
                                                 by rw [hJAdd]; exact hEmitNext,
                                                 by rw [hJAdd]; exact hPNext,
                                                 ?_⟩,
                                                by rw [hJAdd]; exact nat_sub_add1_lt hJLt⟩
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
                                        have hJEq : j.toNat = hdr1.A :=
                                          Nat.le_antisymm hJ (Nat.le_of_not_lt
                                            (hVA ▸ fun hlt => ‹¬ j < s.A1› (BitVec.lt_def.mpr hlt)))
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
                                              (hBaseDef ▸ hPrefPre) (hBaseDef ▸ hPrefPost)
                                              (by
                                                rw [hBaseDef, hLitDef] at hEmit
                                                simpa [hJEq] using hEmit)
                                              hEnd hmEnd
                                      · intro J hJ
                                        rw [fdCtxMem_eq_At] at hm
                                        sym =>
                                          fsteps_nogrp
                                          ftactic => rw [fdCtxMem_eq_At]; framecalc

private theorem fdArenaMem_frame_ands0 (s : FdCtxState) (cx : BitVec 64)
    (aig0Bs aig1Bs : List UInt8)
    (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)) (R : Mem 64 → Prop) :
    ∃ Rloop,
      (∀ (s' : FdCtxState) (cec2' : List UInt8),
        cec2'.length = s.cec2_len.toNat →
        s'.work_ptr = s.work_ptr → s'.work_cap = s.work_cap → s'.cec2_len = s.cec2_len →
        s'.pi_val = s.pi_val → s'.remap1_latch = s.remap1_latch →
        s'.lnxt0 = s.lnxt0 → s'.out0 = s.out0 → s'.lnxt1 = s.lnxt1 → s'.out1 = s.out1 →
        s'.I0 = s.I0 → s'.L0 = s.L0 → s'.O0 = s.O0 → s'.L1 = s.L1 → s'.O1 = s.O1 →
        (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
          fdArenaMem s' cx cec2' piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) =
        (fdCtxMem cx s' ⋆ bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.work_ptr cec2' ⋆
          array (t := i32) s.pi_val piVal ⋆ array (t := i32) s.remap1_latch r1Latch ⋆ Rloop)) := by
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let scrEnd := s.work_ptr.toNat + off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  refine ⟨bytesMem s.aig1_ptr aig1Bs ⋆
    region (s.work_ptr + BitVec.ofNat 64 s.cec2_len.toNat) (off - s.cec2_len.toNat) ⋆
    region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
    region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.lnxt0 lnxt0 ⋆
    region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
    array (t := i32) s.out0 out0 ⋆
    region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
    array (t := i32) s.lnxt1 lnxt1 ⋆
    region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.out1 out1 ⋆
    region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
    region (BitVec.ofNat 64 scrEnd) (cx.toNat - scrEnd) ⋆
    region (cx + BitVec.ofNat 64 fdCtxBytesNat)
      (s.work_ptr.toNat + s.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆ R, ?_⟩
  intro s' cec2' hCL h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  unfold fdArenaMem; dsimp only [off, szPi, szR1, szL0, szO0, scrEnd]
  rw [hCL, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  simp only [Std.ExtHashMap.sep_assoc]
  simp only [sep_pull (array (t := i32) s.remap1_latch r1Latch)]
  simp only [sep_pull (array (t := i32) s.pi_val piVal)]
  simp only [sep_pull (bytesMem s.work_ptr cec2')]
  simp only [sep_pull (bytesMem s.aig0_ptr aig0Bs)]
  simp only [sep_pull (fdCtxMem cx s')]

private theorem fdArenaMem_frame_ands1 (s : FdCtxState) (cx : BitVec 64)
    (aig0Bs aig1Bs : List UInt8)
    (piVal r1Latch lnxt0 out0 lnxt1 out1 : List (BitVec 32)) (R : Mem 64 → Prop) :
    ∃ Rloop,
      (∀ (s' : FdCtxState) (cec2' : List UInt8),
        cec2'.length = s.cec2_len.toNat →
        s'.work_ptr = s.work_ptr → s'.work_cap = s.work_cap → s'.cec2_len = s.cec2_len →
        s'.pi_val = s.pi_val → s'.remap1_latch = s.remap1_latch →
        s'.lnxt0 = s.lnxt0 → s'.out0 = s.out0 → s'.lnxt1 = s.lnxt1 → s'.out1 = s.out1 →
        s'.I0 = s.I0 → s'.L0 = s.L0 → s'.O0 = s.O0 → s'.L1 = s.L1 → s'.O1 = s.O1 →
        (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
          fdArenaMem s' cx cec2' piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R) =
        (fdCtxMem cx s' ⋆ bytesMem s.aig1_ptr aig1Bs ⋆ bytesMem s.work_ptr cec2' ⋆
          array (t := i32) s.pi_val piVal ⋆ array (t := i32) s.remap1_latch r1Latch ⋆ Rloop)) := by
  let off := align8Nat s.cec2_len.toNat
  let szPi := align8Nat (4 * s.I0.toNat)
  let szR1 := align8Nat (4 * s.L1.toNat)
  let szL0 := align8Nat (4 * s.L0.toNat)
  let szO0 := align8Nat (4 * s.O0.toNat)
  let scrEnd := s.work_ptr.toNat + off + szPi + szR1 + szL0 + szO0 + szR1 + szO0
  refine ⟨bytesMem s.aig0_ptr aig0Bs ⋆
    region (s.work_ptr + BitVec.ofNat 64 s.cec2_len.toNat) (off - s.cec2_len.toNat) ⋆
    region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat)) (szPi - 4 * s.I0.toNat) ⋆
    region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.lnxt0 lnxt0 ⋆
    region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat)) (szL0 - 4 * s.L0.toNat) ⋆
    array (t := i32) s.out0 out0 ⋆
    region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat)) (szO0 - 4 * s.O0.toNat) ⋆
    array (t := i32) s.lnxt1 lnxt1 ⋆
    region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat)) (szR1 - 4 * s.L1.toNat) ⋆
    array (t := i32) s.out1 out1 ⋆
    region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat)) (szO0 - 4 * s.O1.toNat) ⋆
    region (BitVec.ofNat 64 scrEnd) (cx.toNat - scrEnd) ⋆
    region (cx + BitVec.ofNat 64 fdCtxBytesNat)
      (s.work_ptr.toNat + s.work_cap.toNat - (cx.toNat + fdCtxBytesNat)) ⋆ R, ?_⟩
  intro s' cec2' hCL h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  unfold fdArenaMem; dsimp only [off, szPi, szR1, szL0, szO0, scrEnd]
  rw [hCL, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  simp only [Std.ExtHashMap.sep_assoc]
  simp only [sep_pull (array (t := i32) s.remap1_latch r1Latch)]
  simp only [sep_pull (array (t := i32) s.pi_val piVal)]
  simp only [sep_pull (bytesMem s.work_ptr cec2')]
  simp only [sep_pull (bytesMem s.aig1_ptr aig1Bs)]
  simp only [sep_pull (fdCtxMem cx s')]

/-- Base WP soundness proof for `fd_emit_ands` over `FdInitBase`. -/
private theorem fd_emit_ands_base_wp (Γ : Env)
    (hWr32 : Γ.Has "fd_wr32" fdWr32Spec) (hPvar : Γ.Has "fd_pvarint" fdPvarintSpec)
    (hRG : Γ.Has "fd_remap_gold_lit" fdRemapGoldLitSpec)
    (hRI : Γ.Has "fd_remap_impl_lit" fdRemapImplLitSpec) :
    ∀ xs m Q X, fdEmitAndsSpecOf (fun h => h) FdInitBase xs m Q X →
      Func.wp Γ fd_emit_ands_body xs m Q X := by
  rintro ⟨cx, isImpl, ⟨⟩⟩ m Q X
    ⟨s, aig0Bs, aig1Bs, rmapBs, cec2Bs, lnxt0, out0, lnxt1, out1, hdr0, hdr1, rm, R,
      hInit, hm, hQ⟩
  rcases hInit with ⟨⟨hM0Max, hM0Sum⟩, ⟨hM1Max, hM1Sum⟩, t⟩
  have hRmap := t.1
  have hIEq := t.2.1
  have hM0 := t.2.2.2.2.1
  have hI0 := t.2.2.2.2.2.1
  have hL0 := t.2.2.2.2.2.2.1
  have hA0 := t.2.2.2.2.2.2.2.2.1
  have hM1 := t.2.2.2.2.2.2.2.2.2.1
  have hI1 := t.2.2.2.2.2.2.2.2.2.2.1
  have hL1 := t.2.2.2.2.2.2.2.2.2.2.2.1
  have hA1 := t.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have tRest := t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNPiM := tRest.1
  have hNGM := tRest.2.1
  have hNOM := tRest.2.2.1
  have hMaxN := tRest.2.2.2.2.1
  have hCecLen := tRest.2.2.2.2.2.1
  have hCecBs := tRest.2.2.2.2.2.2.1
  have hLay := tRest.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hA0Len := hLay.1
  have hA1Len := hLay.2.1
  have hNw0 := hLay.2.2.2.2.2.1
  have hNw1 := hLay.2.2.2.2.2.2.1
  have hRmWf := parseRMap_wf hRmap
  have hNPiM' : s.n_pi_m.toNat = s.I0.toNat + s.L0.toNat + rm.nFree := by
    rw [hNPiM, hI0, hL0]
  have hMaxN' : s.n_pi_m.toNat + 1 + (s.A0.toNat + s.A1.toNat) < fdCecMaxNodesNat := by
    rwa [hA0, hA1, ← hNGM]
  have hRmWf' : rm.Wf s.I0.toNat s.L0.toNat s.L1.toNat := by simpa [hI0, hL0, hL1] using hRmWf
  have hCec64 : cec2Bs.length < 2 ^ 64 := by rw [hCecBs]; exact s.cec2_len.isLt
  have hCecMin : 20 + 8 * (hdr0.A + hdr1.A) ≤ cec2Bs.length := by
    have hOnz : 1 ≤ s.n_out_m.toNat := by rw [hNOM]; split <;> omega
    omega
  rw [← hI0, ← hL0] at hm
  by_cases hIs : isImpl = 0#32
  · have hIsB : (isImpl == 0#32) = true := by simp [hIs]
    simp only [hIsB, ↓reduceIte] at hQ
    obtain ⟨Rloop, hFr⟩ := fdArenaMem_frame_ands0 s cx aig0Bs aig1Bs
      (fdPiValList rm s.I0.toNat) (fdRemap1LatchList s.I0.toNat s.L0.toNat rm)
      lnxt0 out0 lnxt1 out1 R
    have hFr0 := hFr s cec2Bs hCecBs rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine fd_emit_ands_gold Γ hWr32 hPvar hRG cx isImpl hIs m Q X s hdr0 rm cec2Bs aig0Bs
      _ Rloop rfl hA0Len hNw0 ⟨hM0Max, hM0Sum⟩ hM0.symm hI0 hL0 hA0
      hNPiM' hMaxN' hRmWf' (Nat.le_trans (by omega) hCecMin) hCec64
      (by rw [hFr0] at hm; simp only [Std.ExtHashMap.sep_assoc] at hm ⊢; exact hm) ?_ ?_
    · intro cec2' m' hlen hm'
      refine hQ false s cec2' m' hlen (fun h => by cases h) (fun _ => rfl) ?_
      rw [← hI0, ← hL0]
      exact (hFr s cec2' (hlen.trans hCecBs)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).symm ▸ hm'
    · intro pCur cec2' accAnds m' hlen hPre hPost hEm hEnd hm'
      obtain ⟨s1, hs1⟩ : ∃ s1, s1 = { s with pos0 := pCur } := ⟨_, rfl⟩
      rw [← hs1] at hm'
      refine hQ true s1 cec2' m' hlen ?_ (fun h => by cases h) ?_
      · intro _
        refine ⟨accAnds, pCur.toNat, hEnd, by rw [hs1]; simp [BitVec.ofNat_toNat], hPre, ?_, hPost⟩
        simpa [hI0, hL0] using hEm
      · rw [← hI0, ← hL0]
        exact (hFr s1 cec2' (hlen.trans hCecBs)
          (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)
          (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)
          (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)).symm ▸ hm'
  · have hIsB : (isImpl == 0#32) = false := beq_false_of_ne hIs
    simp only [hIsB, Bool.false_eq_true, ↓reduceIte] at hQ
    obtain ⟨Rloop, hFr⟩ := fdArenaMem_frame_ands1 s cx aig0Bs aig1Bs
      (fdPiValList rm s.I0.toNat) (fdRemap1LatchList s.I0.toNat s.L0.toNat rm)
      lnxt0 out0 lnxt1 out1 R
    have hFr0 := hFr s cec2Bs hCecBs rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hI01 : s.I1 = s.I0 := BitVec.eq_of_toNat_eq (by rw [hI1, hI0, hIEq])
    refine fd_emit_ands_impl Γ hWr32 hPvar hRI cx isImpl hIs m Q X s hdr1 rm cec2Bs aig1Bs
      _ Rloop rfl hA1Len hNw1 ⟨hM1Max, hM1Sum⟩ hM1.symm hI1 hL1 hA1 hI01
      hNPiM' hMaxN' hRmWf' (by rw [hA0]; omega) hCec64
      (by rw [hFr0] at hm; simp only [Std.ExtHashMap.sep_assoc] at hm ⊢; exact hm) ?_ ?_
    · intro cec2' m' hlen hm'
      refine hQ false s cec2' m' hlen (fun h => by cases h) (fun _ => rfl) ?_
      rw [← hI0, ← hL0]
      exact (hFr s cec2' (hlen.trans hCecBs)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).symm ▸ hm'
    · intro pCur cec2' accAnds m' hlen hPre hPost hEm hEnd hm'
      obtain ⟨s1, hs1⟩ : ∃ s1, s1 = { s with pos1 := pCur } := ⟨_, rfl⟩
      rw [← hs1] at hm'
      refine hQ true s1 cec2' m' hlen ?_ (fun h => by cases h) ?_
      · intro _
        refine ⟨accAnds, pCur.toNat, hEnd, by rw [hs1]; simp [BitVec.ofNat_toNat], ?_, ?_, ?_⟩
        · simpa [hA0] using hPre
        · simpa [hI0, hL0, hA0] using hEm
        · simpa [hA0, Nat.mul_add, Nat.add_assoc] using hPost
      · rw [← hI0, ← hL0]
        exact (hFr s1 cec2' (hlen.trans hCecBs)
          (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)
          (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)
          (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl) (hs1 ▸ rfl)).symm ▸ hm'

/-- Header-parametric WP soundness for `fd_emit_ands` (`v07` and `v19`). -/
public theorem fd_emit_ands_wp_of {Hdr : Type} (toHdr : Hdr → AigerHdr)
    (initOk : FdInitOkPred Hdr)
    (hToBase : ∀ {s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm},
      initOk s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 h0 h1 rm →
      FdInitBase s cx a0 a1 rmBs cec2 pv r1 l0 o0 l1 o1 (toHdr h0) (toHdr h1) rm)
    (Γ : Env) (hWr32 : Γ.Has "fd_wr32" fdWr32Spec) (hPvar : Γ.Has "fd_pvarint" fdPvarintSpec)
    (hRG : Γ.Has "fd_remap_gold_lit" fdRemapGoldLitSpec)
    (hRI : Γ.Has "fd_remap_impl_lit" fdRemapImplLitSpec) :
    ∀ xs m Q X, fdEmitAndsSpecOf toHdr initOk xs m Q X →
      Func.wp Γ fd_emit_ands_body xs m Q X := by
  rintro ⟨cx, isImpl, ⟨⟩⟩ m Q X
    ⟨s, a0, a1, rmBs, cec2, l0, o0, l1, o1, h0, h1, rm, R, hInit, hm, hQ⟩
  exact fd_emit_ands_base_wp Γ hWr32 hPvar hRG hRI (cx, isImpl, ()) m Q X
    ⟨s, a0, a1, rmBs, cec2, l0, o0, l1, o1, toHdr h0, toHdr h1, rm, R, hToBase hInit, hm, hQ⟩

/-- WP soundness proof for `fd_emit_ands` against `fdEmitAndsSpec`. -/
public theorem fd_emit_ands_wp (Γ : Env)
    (hWr32 : Γ.Has "fd_wr32" fdWr32Spec) (hPvar : Γ.Has "fd_pvarint" fdPvarintSpec)
    (hRG : Γ.Has "fd_remap_gold_lit" fdRemapGoldLitSpec)
    (hRI : Γ.Has "fd_remap_impl_lit" fdRemapImplLitSpec) :
    ∀ xs m Q X, fdEmitAndsSpec xs m Q X → Func.wp Γ fd_emit_ands_body xs m Q X :=
  fd_emit_ands_wp_of (fun h => h) FdInitOk fdInitOk_to_base Γ hWr32 hPvar hRG hRI

end LeanQbe.T.Examples.Cec.FrontDoor.Proofs
