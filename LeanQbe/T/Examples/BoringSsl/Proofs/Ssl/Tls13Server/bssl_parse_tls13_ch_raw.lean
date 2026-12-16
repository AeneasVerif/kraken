/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `bssl_parse_tls13_ch_raw`
(`Proofs.Ssl.Tls13Server.bssl_parse_tls13_ch_raw`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Server
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Server
open scoped LeanQbe.T.FC

private theorem region72_split71 (p : BitVec 64) :
    region p 72 = (region p 71 ⋆ region (p + 71#64) 1) :=
  region_split (n1 := 71) (n2 := 1) (by decide)

private theorem region71_of_p256_flags (p : BitVec 64)
    (b0 b1 b2 b3 b4 b5 : BitVec 8) {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 65 ⋆ cell (t := i8) (p + 65#64) b0 ⋆ cell (t := i8) (p + 66#64) b1 ⋆
      cell (t := i8) (p + 67#64) b2 ⋆ cell (t := i8) (p + 68#64) b3 ⋆
      cell (t := i8) (p + 69#64) b4 ⋆ cell (t := i8) (p + 70#64) b5 ⋆ F) m) :
    (region p 71 ⋆ F) m := by
  have h0 : (region p 65 ⋆ region (p + 65#64) 1 ⋆ region (p + 66#64) 1 ⋆ region (p + 67#64) 1 ⋆
      region (p + 68#64) 1 ⋆ region (p + 69#64) 1 ⋆ region (p + 70#64) 1 ⋆ F) m := by
    framecalc using hm
  rw [show (71 : Nat) = 65 + (1 + (1 + (1 + (1 + (1 + 1))))) from rfl,
      region_split (by decide), region_split (by decide), region_split (by decide),
      region_split (by decide), region_split (by decide), region_split (by decide)]
  framecalc using h0

private theorem with_mem_raw {P : Mem 64 → Prop} {m : Mem 64}
    (k : ∀ m', m' = m → P m') : P m := k m rfl

public theorem bssl_parse_tls13_ch_raw_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hCore : Γ.Has "chp_parse_ch_core" (chpParseChCoreSpec ro)) :
    ∀ xs m Q X, bsslParseTls13ChRawSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_parse_tls13_ch_raw_body xs m Q X := by
  rintro ⟨bodyPtr, bodyLen, outSidPtr, outSidLenPtr, outKsPtr, outKsLenPtr, ⟨⟩⟩ m Q X hPre
  have h69 : BitVec.signExtend 64 ((65 : BitVec 32) + 4) = 69#64 := by decide
  have h70 : BitVec.signExtend 64 ((65 : BitVec 32) + 5) = 70#64 := by decide
  have hSext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  dsimp only [bsslParseTls13ChRawSpec] at hPre
  dsimp only [Func.wpRoInd, bssl_parse_tls13_ch_raw_body]
  by_cases hlt : bodyLen.toNat < 42
  · rw [ite_eq_left hlt] at hPre
    obtain ⟨R, hm, hQ⟩ := hPre
    sym =>
      fsteps_nogrp
      ftactic =>
        rename_i pBuf bsBuf _ hlBuf _ m1 _ done hd hm1
        refine ⟨fun r m2 => r = (-50#32, ()) ∧ m2 = m1, _, hCore _ m1 _ _ ?_,
          fun ⟨rc, ⟨⟩⟩ m2 ⟨hrc, hm2⟩ => ?_, fun _ _ _ _ h => h⟩
        · dsimp only [vals, Arg.val, chpParseChCoreSpec]; rw [ite_eq_left hlt]; exact ⟨rfl, rfl⟩
        · cases hrc; cases hm2
          sym =>
            fsteps_nogrp
            tactic =>
              have hm1' := sep_of_eq_m (by assumption : (cell64 outKsLenPtr 0#64 ⋆ R) _) hm1
              refine stackalloc_exit (H := cell64 outKsLenPtr 0#64 ⋆ R)
                (by framecalc using hm1') hQ
  · rw [ite_eq_right hlt] at hPre
    obtain ⟨body, R, hbl, hm, hBr, hPost⟩ := hPre
    let sidReg := if outSidPtr = 0#64 then emp else region outSidPtr 32
    let ksReg := if outKsPtr = 0#64 then emp else region outKsPtr 32
    have hProps := chpParseChCorePure_props body
    obtain ⟨mRest0, _, hmReg0, hStep0⟩ := sep_preserve_ro_disj (roMem := ro.mem)
      (q := outKsLenPtr) (n := 8)
      (Rest := sidReg ⋆ region outSidLenPtr 8 ⋆ ksReg ⋆ R) (by fperm hm)
    sym =>
      fstep
      ftactic =>
        rename_i m0 hm0 hm0Tr
        refine ⟨⟨by decide, by decide, by decide⟩,
          fun pBuf bsBuf _ hlBuf hBufRo m1 hm1Eq done hd => ?_⟩
        have hm1 : (sidReg ⋆ region outSidLenPtr 8 ⋆ ksReg ⋆ cell64 outKsLenPtr 0#64 ⋆ R ⋆
            bytes pBuf bsBuf) m1 := by
          have h := sep_of_eq_m hm0 hm1Eq
          dsimp only [sidReg, ksReg] at h ⊢; framecalc using h
        have hm1Tr : (cell64 outKsLenPtr 0#64 ⋆ Eq mRest0 ⋆ bytes pBuf bsBuf) m1 := by
          have h := sep_of_eq_m hm0Tr hm1Eq; framecalc using h
        sym =>
          fsteps_nogrp
          ftactic =>
            refine with_mem_raw fun mCur hmCurEq => ?_
            have hBuf72 : (sidReg ⋆ region outSidLenPtr 8 ⋆ ksReg ⋆ cell64 outKsLenPtr 0#64 ⋆ R ⋆
                region pBuf 71 ⋆ region (pBuf + 71#64) 1) mCur := by
              have h72 : (sidReg ⋆ region outSidLenPtr 8 ⋆ ksReg ⋆ cell64 outKsLenPtr 0#64 ⋆ R ⋆
                  region pBuf 72) mCur := by subst hmCurEq; framecalc
              rw [region72_split71 pBuf] at h72; framecalc using h72
            have hmTrCur : (cell64 outKsLenPtr 0#64 ⋆ Eq mRest0 ⋆ region pBuf 72) mCur := by
              subst hmCurEq; framecalc
            have hBr1 : BytesReadableDisj ro (cell64 outKsLenPtr 0#64 ⋆ region (pBuf + 71#64) 1 ⋆ R)
                mCur bodyPtr body := by
              rcases hBr with hR | ⟨hdisj, R_ro, hro⟩
              · exact bytesReadableDisj_weaken_frame (P := cell64 outKsLenPtr 0#64 ⋆
                  region (pBuf + 71#64) 1) (Or.inl hR)
              · right; refine ⟨?_, R_ro, hro⟩
                obtain ⟨m0', mp, hu, _, hm0', ⟨pkTr, hpkTrL, rfl⟩⟩ := sep_iff.mp
                  (show ((cell64 outKsLenPtr 0#64 ⋆ Eq mRest0) ⋆ region pBuf 72) mCur by
                    fperm hmTrCur)
                have hm0D : m0'.inter ro.mem = ∅ := (hStep0 (Int.toBytes 8 (0#64).toInt) m0'
                  (by decide) (by simpa [cell64, cell, bytes] using hm0')).2 hdisj
                have hmpD : (pkTr.At pBuf).inter ro.mem = ∅ :=
                  at_inter_empty_of_len_eq (by omega) hBufRo
                rw [← hu]; exact inter_union_empty hm0D hmpD
            cases hres : chpParseChCorePure body with
            | err code =>
              rw [hres] at hPost hProps
              have hSlt : BitVec.slt code 0#32 = true := by
                rw [BitVec.slt]; exact decide_eq_true hProps
              refine ⟨fun r m2 => r = (code, ()) ∧
                  (sidReg ⋆ region outSidLenPtr 8 ⋆ ksReg ⋆ region pBuf 71 ⋆
                    cell64 outKsLenPtr 0#64 ⋆ region (pBuf + 71#64) 1 ⋆ R) m2, _,
                hCore _ mCur _ _ ?_, fun ⟨rc, ⟨⟩⟩ m2 ⟨hrc, hm2⟩ => ?_, fun _ _ _ _ h => h⟩
              · dsimp only [vals, Arg.val, chpParseChCoreSpec]; rw [ite_eq_right hlt]
                simp only [hSext0, BitVec.add_zero]
                refine ⟨body, cell64 outKsLenPtr 0#64 ⋆ region (pBuf + 71#64) 1 ⋆ R, hbl, ?_⟩
                rw [hres]
                exact ⟨by dsimp only [sidReg, ksReg] at hBuf72; framecalc using hBuf72, hBr1,
                  fun m' hm' => ⟨rfl, by fperm hm'⟩⟩
              · cases hrc
                sym =>
                  fsteps_nogrp
                  tactic =>
                    refine stackalloc_exit
                      (H := sidReg ⋆ region outSidLenPtr 8 ⋆ ksReg ⋆ cell64 outKsLenPtr 0#64 ⋆ R)
                      (by rw [region72_split71 pBuf]; framecalc using hm2) hPost
            | ok cipher sid grpBits ox op =>
              rw [hres] at hPost hProps
              have hPos := bv32_slt_zext16_false cipher
              let xPre := if outKsPtr = 0#64 ∨ !ox.isSome then emp else region outKsPtr 32
              let xHold := if outKsPtr = 0#64 ∨ !ox.isSome then ksReg else emp
              have hKsSp : ksReg = (xPre ⋆ xHold) := by
                dsimp only [xPre, xHold, ksReg]
                by_cases h0 : outKsPtr = 0#64
                · simp [h0, sep_emp]
                · cases ox <;> simp [h0, emp_sep, sep_emp]
              have hBr2 : BytesReadableDisj ro
                  (xHold ⋆ cell64 outKsLenPtr 0#64 ⋆ region (pBuf + 71#64) 1 ⋆ R)
                  mCur bodyPtr body := by
                have h := bytesReadableDisj_weaken_frame (P := xHold) hBr1
                rwa [← sep_assoc, ← sep_assoc] at h
              refine ⟨fun r m2 => r = (cipher.setWidth 32, ()) ∧
                  ∃ (f0 f2 f3 : BitVec 8),
                    ((if outSidPtr = 0#64 then emp
                      else Eq (sid.At outSidPtr) ⋆
                        region (outSidPtr + BitVec.ofNat 64 sid.length) (32 - sid.length)) ⋆
                      cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆
                      (if outKsPtr = 0#64 then emp
                       else match (motive := Option (List UInt8) →
                           Std.ExtHashMap (BitVec 64) UInt8 → Prop) ox with
                         | some x => Eq (x.At outKsPtr) | none => emp) ⋆
                      region pBuf 65 ⋆
                      cell (t := i8) (pBuf + 65#64) f0 ⋆ cell (t := i8) (pBuf + 66#64) grpBits ⋆
                      cell (t := i8) (pBuf + 67#64) f2 ⋆ cell (t := i8) (pBuf + 68#64) f3 ⋆
                      cell (t := i8) (pBuf + 69#64) (if ox.isSome then 1#8 else 0#8) ⋆
                      cell (t := i8) (pBuf + 70#64) (if op.isSome then 1#8 else 0#8) ⋆
                      xHold ⋆ cell64 outKsLenPtr 0#64 ⋆ region (pBuf + 71#64) 1 ⋆ R) m2, _,
                hCore _ mCur _ _ ?_, fun ⟨rc, ⟨⟩⟩ m2 ⟨hrc, f0, f2, f3, hm2⟩ => ?_,
                fun _ _ _ _ h => h⟩
              · dsimp only [vals, Arg.val, chpParseChCoreSpec]; rw [ite_eq_right hlt]
                simp only [hSext0, BitVec.add_zero]
                refine ⟨body, xHold ⋆ cell64 outKsLenPtr 0#64 ⋆ region (pBuf + 71#64) 1 ⋆ R,
                  hbl, ?_⟩
                rw [hres]
                refine ⟨?_, hBr2, fun f0 f2 f3 m' hm' => ⟨rfl, f0, f2, f3, ?_⟩⟩
                · rw [hKsSp] at hBuf72; dsimp only [sidReg, xPre] at hBuf72; framecalc using hBuf72
                · cases op with
                  | none =>
                    by_cases h0p : pBuf = 0#64 <;> by_cases h0k : outKsPtr = 0#64 <;>
                      cases ox <;> simp only [h0p, h0k, ↓reduceIte] at hm' ⊢ <;> fperm hm'
                  | some p2 =>
                    have hpL := hProps.2.2.2 p2 rfl
                    by_cases h0p : pBuf = 0#64 <;> by_cases h0k : outKsPtr = 0#64 <;>
                      cases ox <;> simp only [h0p, h0k, ↓reduceIte] at hm' ⊢ <;> framecalc using hm'
              · cases hrc
                cases ox with
                | some x =>
                  cases op with
                  | some p2 =>
                    have hpL := hProps.2.2.2 p2 rfl
                    dsimp only [Option.isSome] at hm2
                    sym =>
                      fsteps
                      tactic =>
                        rename_i m3 hm3
                        have h71 := region71_of_p256_flags pBuf f0 grpBits f2 f3 1#8 1#8
                          (m := m3) (by framecalc using hm3)
                        refine stackalloc_exit
                          (H := (if outSidPtr = 0#64 then emp
                              else Eq (sid.At outSidPtr) ⋆
                                region (outSidPtr + BitVec.ofNat 64 sid.length)
                                  (32 - sid.length)) ⋆
                            cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆
                            (if outKsPtr = 0#64 then emp else Eq (x.At outKsPtr)) ⋆
                            cell64 outKsLenPtr 32#64 ⋆ R)
                          (by
                            rw [region72_split71 pBuf]
                            simp only [Option.isSome, Bool.not_true, Bool.false_eq_true, or_false]
                              at h71
                            by_cases h0k : outKsPtr = 0#64
                            · simp only [h0k, ↓reduceIte] at h71 ⊢; framecalc using h71
                            · simp only [h0k, ↓reduceIte] at h71 ⊢; framecalc using h71)
                          hPost
                  | none =>
                    dsimp only [Option.isSome] at hm2
                    sym =>
                      fsteps
                      tactic =>
                        rename_i m3 hm3
                        have h71 := region71_of_p256_flags pBuf f0 grpBits f2 f3 1#8 0#8
                          (m := m3) (by framecalc using hm3)
                        refine stackalloc_exit
                          (H := (if outSidPtr = 0#64 then emp
                              else Eq (sid.At outSidPtr) ⋆
                                region (outSidPtr + BitVec.ofNat 64 sid.length)
                                  (32 - sid.length)) ⋆
                            cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆
                            (if outKsPtr = 0#64 then emp else Eq (x.At outKsPtr)) ⋆
                            cell64 outKsLenPtr 32#64 ⋆ R)
                          (by
                            rw [region72_split71 pBuf]
                            simp only [Option.isSome, Bool.not_true, Bool.false_eq_true, or_false]
                              at h71
                            by_cases h0k : outKsPtr = 0#64
                            · simp only [h0k, ↓reduceIte] at h71 ⊢; framecalc using h71
                            · simp only [h0k, ↓reduceIte] at h71 ⊢; framecalc using h71)
                          hPost
                | none =>
                  cases op with
                  | some p2 =>
                    have hpL := hProps.2.2.2 p2 rfl
                    dsimp only [Option.isSome] at hm2
                    sym =>
                      fsteps
                      tactic =>
                        rename_i m3 hm3
                        have h71 := region71_of_p256_flags pBuf f0 grpBits f2 f3 0#8 1#8
                          (m := m3) (by framecalc using hm3)
                        refine stackalloc_exit
                          (H := (if outSidPtr = 0#64 then emp
                              else Eq (sid.At outSidPtr) ⋆
                                region (outSidPtr + BitVec.ofNat 64 sid.length)
                                  (32 - sid.length)) ⋆
                            cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆
                            ksReg ⋆ cell64 outKsLenPtr 65#64 ⋆ R)
                          (by
                            rw [region72_split71 pBuf]
                            simp only [Option.isSome, Bool.not_false, or_true, ↓reduceIte] at h71
                            dsimp only [ksReg]
                            by_cases h0k : outKsPtr = 0#64 <;>
                              simp only [h0k, ↓reduceIte] at h71 ⊢ <;> framecalc using h71) hPost
                  | none =>
                    dsimp only [Option.isSome] at hm2
                    sym =>
                      fsteps
                      tactic =>
                        have h71 := region71_of_p256_flags pBuf f0 grpBits f2 f3 0#8 0#8
                          (m := m2) (by framecalc using hm2)
                        refine stackalloc_exit
                          (H := (if outSidPtr = 0#64 then emp
                              else Eq (sid.At outSidPtr) ⋆
                                region (outSidPtr + BitVec.ofNat 64 sid.length)
                                  (32 - sid.length)) ⋆
                            cell64 outSidLenPtr (BitVec.ofNat 64 sid.length) ⋆
                            ksReg ⋆ cell64 outKsLenPtr 0#64 ⋆ R)
                          (by
                            rw [region72_split71 pBuf]
                            simp only [Option.isSome, Bool.not_false, or_true, ↓reduceIte] at h71
                            dsimp only [ksReg]
                            by_cases h0k : outKsPtr = 0#64 <;>
                              simp only [h0k, ↓reduceIte] at h71 ⊢ <;> framecalc using h71) hPost

#assert_std3 bssl_parse_tls13_ch_raw_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Server
