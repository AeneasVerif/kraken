/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Header
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Common
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Header
public import LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.Header
public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.Inv
public import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Common
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.Arith

/-!
# WP Proofs for AIGER 1.9 Reset Checker & Context Init (`Cec/FrontDoor19/Proofs/CheckReset.lean`)

Proves `fd19_latch_rst_wp`, `fd19_scan_gold_resets_wp`, `fd19_check_resets_wp`, and
`fd19_init_ctx_wp` (`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.FrontDoor19.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofKit
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem rd32At)
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec

/-! ## 1. `fd19_latch_rst` -/

private theorem bytesMem_focus_byte (b p : BitVec 64) (bs : List UInt8)
    (hp : p.toNat < bs.length) :
    bytesMem b bs =
      (bytesMem b (bs.take p.toNat) ⋆
        (cell (t := i8) (b + p) bs[p.toNat].toBitVec ⋆
          bytesMem (b + BitVec.ofNat 64 (p.toNat + 1)) (bs.drop (p.toNat + 1)))) := by
  have hOf : BitVec.ofNat 64 p.toNat = p := BitVec.eq_of_toNat_eq (by simp)
  have h1 := bytesMem_split b bs (by omega : p.toNat ≤ bs.length)
  rw [List.drop_eq_getElem_cons hp, bytesMem_cons] at h1
  have hAdd : b + BitVec.ofNat 64 p.toNat + 1#64 = b + BitVec.ofNat 64 (p.toNat + 1) :=
    ptr_add_ofNat_assoc b p.toNat 1
  rw [hAdd, hOf] at h1
  exact h1

/-- FrameCalc V2 WP soundness for `fd19_latch_rst`. -/
public theorem fd19_latch_rst_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec) :
    ∀ xs m Q X, fd19LatchRstSpec xs m Q X → Func.wp Γ fd19_latch_rst_body xs m Q X := by
  rintro ⟨b, n, pos, vI, idx, maxlit, ⟨⟩⟩ m Q X
    ⟨bs, M, R, hLen, hNw, hMaxM, hML, hIBd, hm, hQ⟩
  sym =>
    fsteps_nogrp
    fcall hPnum
    rename_i ok1 p1 nxt1 hN1T hN1F
    fsteps_nogrp
    · ftactic => intro h; cases h
    · ftactic => exact hm
    · ftactic => intro h; cases h
    · ftactic => exact hm
    · tactic =>
        have hOk1 : ok1 = true := ‹ok1 = true›
        have hNxtLe : nxt1.toNat ≤ 2 * M + 1 := by
          have : ¬ maxlit.toNat < nxt1.toNat := ‹¬ maxlit.toNat < nxt1.toNat›
          omega
        have hP1LtN : p1.toNat < n.toNat := by
          have : ¬ n.toNat ≤ p1.toNat := ‹¬ n.toNat ≤ p1.toNat›
          omega
        have hP1LtBs : p1.toNat < bs.length := by omega
        have hDecNxt : parseDec (bs.take n.toNat) pos.toNat =
            some (UInt32.ofBitVec nxt1, p1.toNat) := hN1T hOk1
        have hm' := hm
        rw [bytesMem_focus_byte b p1 bs hP1LtBs] at hm'
        clear hm
        sym =>
          fsteps_nogrp
          · ftactic =>
              intro _
              have hP1Add : p1.toNat + 1 = (p1 + 1#64).toNat := by
                have := n.isLt; c0_bv_omega [hP1LtN]
              have hByte : bs[p1.toNat] = 10 :=
                fd19_u8_eq_of_zext_nat (by decide : 10 < 256) (by simpa using hc)
              have hBs10 : (bs.take n.toNat)[p1.toNat]'(by
                  simp [List.length_take, Nat.min_eq_left hLen]; exact hP1LtN) = 10 := by
                rw [List.getElem_take]; exact hByte
              refine ⟨UInt32.ofBitVec nxt1, .zero, ?_, rfl⟩
              unfold parseOneLatch
              simp only [hDecNxt, UInt32.toNat_ofBitVec,
                show ¬ 2 * M + 1 < nxt1.toNat by omega, ↓reduceIte,
                show p1.toNat < (bs.take n.toNat).length by
                  simp [List.length_take, Nat.min_eq_left hLen]; exact hP1LtN,
                ↓reduceDIte, hBs10, beq_self_eq_true, hP1Add]
              rfl
          · ftactic =>
              rw [← bytesMem_focus_byte b p1 bs hP1LtBs] at hm'; exact hm'
          · ftactic => intro h; cases h
          · ftactic =>
              rw [← bytesMem_focus_byte b p1 bs hP1LtBs] at hm'; exact hm'
          · tactic =>
              rw [← bytesMem_focus_byte b p1 bs hP1LtBs] at hm'
              have hBsP1 : (bs.take n.toNat)[p1.toNat]'(by
                  simp [List.length_take, Nat.min_eq_left hLen]; exact hP1LtN) = 32 := by
                have hByte : bs[p1.toNat] = 32 :=
                  fd19_u8_eq_of_zext_nat (by decide : 32 < 256) (by simpa using hc)
                rw [List.getElem_take]; exact hByte
              have hP1Add : (p1 + 1#64).toNat = p1.toNat + 1 := by
                have := n.isLt; c0_bv_omega [hP1LtN]
              sym =>
                fcall hPnum using hm'
                rename_i ok2 p2 rst2 hN2T hN2F
                fsteps_nogrp
                · fcall hPch
                  rename_i ok3 p3 hChT hChF
                  fsteps_nogrp
                  · ftactic =>
                      intro _
                      have hDecRst : parseDec (bs.take n.toNat) (p1.toNat + 1) =
                          some (UInt32.ofBitVec rst2, p2.toNat) := by
                        simpa [hP1Add] using hN2T ‹ok2 = true›
                      have hChEnd : parseCh (bs.take n.toNat) p2.toNat 10 = some p3.toNat :=
                        hChT ‹ok3 = true›
                      have hRstEq0 : UInt32.ofBitVec rst2 = 0 := by
                        rw [‹rst2 = 0#32›]; rfl
                      refine ⟨UInt32.ofBitVec nxt1, .zero, ?_, rfl⟩
                      unfold parseOneLatch
                      simp only [hDecNxt, UInt32.toNat_ofBitVec,
                        show ¬ 2 * M + 1 < nxt1.toNat by omega, ↓reduceIte,
                        show p1.toNat < (bs.take n.toNat).length by
                          simp [List.length_take, Nat.min_eq_left hLen]; exact hP1LtN,
                        ↓reduceDIte, hBsP1, show ((32 : UInt8) == 10) = false by decide,
                        beq_self_eq_true, hDecRst, hChEnd, hRstEq0, Bool.false_eq_true, ↓reduceIte]
                  · ftactic => exact hm'
                  · ftactic =>
                      intro _
                      have hDecRst : parseDec (bs.take n.toNat) (p1.toNat + 1) =
                          some (UInt32.ofBitVec rst2, p2.toNat) := by
                        simpa [hP1Add] using hN2T ‹ok2 = true›
                      have hChEnd : parseCh (bs.take n.toNat) p2.toNat 10 = some p3.toNat :=
                        hChT ‹ok3 = true›
                      have hRstEq1 : UInt32.ofBitVec rst2 = 1 := by
                        rw [‹rst2 = 1#32›]; rfl
                      refine ⟨UInt32.ofBitVec nxt1, .one, ?_, rfl⟩
                      unfold parseOneLatch
                      simp only [hDecNxt, UInt32.toNat_ofBitVec,
                        show ¬ 2 * M + 1 < nxt1.toNat by omega, ↓reduceIte,
                        show p1.toNat < (bs.take n.toNat).length by
                          simp [List.length_take, Nat.min_eq_left hLen]; exact hP1LtN,
                        ↓reduceDIte, hBsP1, show ((32 : UInt8) == 10) = false by decide,
                        beq_self_eq_true, hDecRst, hChEnd, hRstEq1,
                        show ((1 : UInt32) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
                  · ftactic => exact hm'
                  · ftactic =>
                      intro _
                      have hDecRst : parseDec (bs.take n.toNat) (p1.toNat + 1) =
                          some (UInt32.ofBitVec rst2, p2.toNat) := by
                        simpa [hP1Add] using hN2T ‹ok2 = true›
                      have hChEnd : parseCh (bs.take n.toNat) p2.toNat 10 = some p3.toNat :=
                        hChT ‹ok3 = true›
                      have hRstNe0 : UInt32.ofBitVec rst2 ≠ 0 := fun h =>
                        ‹rst2 ≠ 0#32› (by simpa using congrArg UInt32.toBitVec h)
                      have hRstNe1 : UInt32.ofBitVec rst2 ≠ 1 := fun h =>
                        ‹rst2 ≠ 1#32› (by simpa using congrArg UInt32.toBitVec h)
                      have hTarget : (2#32 * (vI + 1#32 + idx)).toNat =
                          2 * (vI.toNat + 1 + idx.toNat) := by
                        c0_bv_omega [hIBd]
                      have hRstEq : (UInt32.ofBitVec rst2).toNat =
                          2 * (vI.toNat + 1 + idx.toNat) := by
                        rw [UInt32.toNat_ofBitVec, ‹rst2 = 2#32 * (vI + 1#32 + idx)›, hTarget]
                      refine ⟨UInt32.ofBitVec nxt1, .undef, ?_, rfl⟩
                      unfold parseOneLatch
                      simp only [hDecNxt, UInt32.toNat_ofBitVec,
                        show ¬ 2 * M + 1 < nxt1.toNat by omega, ↓reduceIte,
                        show p1.toNat < (bs.take n.toNat).length by
                          simp [List.length_take, Nat.min_eq_left hLen]; exact hP1LtN,
                        ↓reduceDIte, hBsP1, show ((32 : UInt8) == 10) = false by decide,
                        beq_self_eq_true, hDecRst, hChEnd,
                        show (UInt32.ofBitVec rst2 == 0) = false from beq_false_of_ne hRstNe0,
                        show (UInt32.ofBitVec rst2 == 1) = false from beq_false_of_ne hRstNe1,
                        Bool.false_eq_true, hRstEq, beq_self_eq_true]
                  · ftactic => exact hm'
                  · ftactic => intro h; cases h
                  · ftactic => exact hm'
                  · ftactic => intro h; cases h
                  · ftactic => exact hm'
                · ftactic => intro h; cases h
                · ftactic => exact hm'
    · ftactic => intro h; cases h
    · ftactic => exact hm

/-! ## 2. `fd19_scan_gold_resets` -/

private theorem fdArenaMem_split_lnxt0 (s : FdCtxState) (cx : BitVec 64)
    (cec2Bs : List UInt8) (piVal r1Latch out0 lnxt1 out1 : List (BitVec 32)) :
    ∃ R_ar : Mem 64 → Prop,
      ∀ (lnxt0 : List (BitVec 32)) m,
        fdArenaMem s cx cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 m ↔
          (fdCtxMem cx s ⋆ array (t := i32) s.lnxt0 lnxt0 ⋆ R_ar) m := by
  unfold fdArenaMem
  let base := s.work_ptr.toNat + align8Nat s.cec2_len.toNat +
    align8Nat (4 * s.I0.toNat) + align8Nat (4 * s.L1.toNat) +
    align8Nat (4 * s.L0.toNat) + align8Nat (4 * s.O0.toNat) +
    align8Nat (4 * s.L1.toNat) + align8Nat (4 * s.O0.toNat)
  let arr32 : BitVec 64 → List (Val i32) → Mem 64 → Prop := array
  let P_pre := bytesMem s.work_ptr cec2Bs ⋆
    region (s.work_ptr + BitVec.ofNat 64 cec2Bs.length)
      (align8Nat s.cec2_len.toNat - cec2Bs.length) ⋆
    arr32 s.pi_val piVal ⋆
    region (s.pi_val + BitVec.ofNat 64 (4 * s.I0.toNat))
      (align8Nat (4 * s.I0.toNat) - 4 * s.I0.toNat) ⋆
    arr32 s.remap1_latch r1Latch ⋆
    region (s.remap1_latch + BitVec.ofNat 64 (4 * s.L1.toNat))
      (align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat) ⋆
    region (s.lnxt0 + BitVec.ofNat 64 (4 * s.L0.toNat))
      (align8Nat (4 * s.L0.toNat) - 4 * s.L0.toNat) ⋆
    arr32 s.out0 out0 ⋆
    region (s.out0 + BitVec.ofNat 64 (4 * s.O0.toNat))
      (align8Nat (4 * s.O0.toNat) - 4 * s.O0.toNat) ⋆
    arr32 s.lnxt1 lnxt1 ⋆
    region (s.lnxt1 + BitVec.ofNat 64 (4 * s.L1.toNat))
      (align8Nat (4 * s.L1.toNat) - 4 * s.L1.toNat) ⋆
    arr32 s.out1 out1 ⋆
    region (s.out1 + BitVec.ofNat 64 (4 * s.O1.toNat))
      (align8Nat (4 * s.O0.toNat) - 4 * s.O1.toNat) ⋆
    region (BitVec.ofNat 64 base) (cx.toNat - base) ⋆
    region (cx + BitVec.ofNat 64 fdCtxBytesNat)
      (s.work_ptr.toNat + s.work_cap.toNat - (cx.toNat + fdCtxBytesNat))
  refine ⟨P_pre, fun lnxt0 m => ?_⟩
  constructor <;>
    · intro hm; dsimp only [P_pre, arr32, base] at *; framecalc using hm

/-- FrameCalc V2 WP soundness for `fd19_scan_gold_resets`. -/
public theorem fd19_scan_gold_resets_wp (Γ : Env)
    (hLatchRst : Γ.Has "fd19_latch_rst" fd19LatchRstSpec) :
    ∀ xs m Q X, fd19ScanGoldResetsSpec xs m Q X →
      Func.wp Γ fd19_scan_gold_resets_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X
    ⟨s, aig0Bs, aig1Bs, rmapBs, cec2Bs, piVal, r1Latch, lnxt0, out0, lnxt1, out1,
      hdr0, hdr1, rm, R, hInit, hm, hQ⟩
  rcases hInit with
    ⟨⟨_, hHdr0⟩, _, _, _, _, _, _, _, hM0, hI0, hL0, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, hL0Len, _, _, _, hLay⟩
  rcases hLay with ⟨hA0L, _, _, _, _, hA0Nw, _, _⟩
  rcases parseAigerHdr19_props hHdr0 with
    ⟨hMaxM0, hSumM0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hMaxM0' : hdr0.M ≤ fdAigerMaxMNat := hMaxM0
  have hTake0 : aig0Bs.take s.aig0_len.toNat = aig0Bs := by rw [hA0L, List.take_length]
  have hA0L' : s.aig0_len.toNat ≤ aig0Bs.length := Nat.le_of_eq hA0L
  have hM02 : (2#32 * s.M0 + 1#32).toNat = 2 * hdr0.M + 1 := by
    have hM := hMaxM0'; unfold fdAigerMaxMNat at hM; c0_bv_omega [hM0]
  obtain ⟨R_ar, hAr⟩ := fdArenaMem_split_lnxt0 s cx cec2Bs piVal r1Latch out0 lnxt1 out1
  have hm0 : (Eq ((toFdCtx s).toBytes.At cx) ⋆ array (t := i32) s.lnxt0 lnxt0 ⋆
      bytesMem s.aig0_ptr aig0Bs ⋆ R_ar ⋆ R) m := by
    have h0 : (bytesMem s.aig0_ptr aig0Bs ⋆
        (fdArenaMem s cx cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 ⋆ R)) m := by
      framecalc using hm
    rcases sep_iff.mp h0 with ⟨m1, m1', h1, hd1, hm1, hm1'⟩
    rcases sep_iff.mp hm1' with ⟨m2, m2', h2, hd2, hm2, hm2'⟩
    have h1' : (bytesMem s.aig0_ptr aig0Bs ⋆
        ((fdCtxMem cx s ⋆ array (t := i32) s.lnxt0 lnxt0 ⋆ R_ar) ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m1', h1, hd1, hm1,
        sep_iff.mpr ⟨m2, m2', h2, hd2, (hAr lnxt0 m2).mp hm2, hm2'⟩⟩
    rw [fdCtxMem_eq_At] at h1'
    framecalc using h1'
  clear hm
  have hFinish : ∀ (curLnxt : List (BitVec 32)) m',
      (bytesMem s.aig0_ptr aig0Bs ⋆ array (t := i32) s.lnxt0 curLnxt ⋆
        Eq ((toFdCtx s).toBytes.At cx) ⋆ R_ar ⋆ R) m' →
      (bytesMem s.aig0_ptr aig0Bs ⋆
        fdArenaMem s cx cec2Bs piVal r1Latch curLnxt out0 lnxt1 out1 ⋆ R) m' := by
    intro curLnxt m' hm'
    rw [← fdCtxMem_eq_At] at hm'
    have h0 : (bytesMem s.aig0_ptr aig0Bs ⋆
        ((fdCtxMem cx s ⋆ array (t := i32) s.lnxt0 curLnxt ⋆ R_ar) ⋆ R)) m' := by
      framecalc using hm'
    rcases sep_iff.mp h0 with ⟨m1, m1', h1, hd1, hm1, hm1'⟩
    rcases sep_iff.mp hm1' with ⟨m2, m2', h2, hd2, hm2, hm2'⟩
    have hOut : (bytesMem s.aig0_ptr aig0Bs ⋆
        (fdArenaMem s cx cec2Bs piVal r1Latch curLnxt out0 lnxt1 out1 ⋆ R)) m' :=
      sep_iff.mpr ⟨m1, m1', h1, hd1, hm1,
        sep_iff.mpr ⟨m2, m2', h2, hd2, (hAr curLnxt m2).mpr hm2, hm2'⟩⟩
    framecalc using hOut
  sym =>
    fsteps_nogrp
    floop (p0 : BitVec 64) (_ok : Bool) (_cls : BitVec 32) (i : BitVec 32)
      ghost (curLnxt : List (BitVec 32)) (accLn : Array UInt32) (accLr : Array LatchReset)
      inv
        (hI : i.toNat ≤ hdr0.L)
        (hLen' : curLnxt.length = hdr0.L)
        (hAccLn : accLn.size = i.toNat)
        (hAccLr : accLr.size = i.toNat)
        (hPref : ∀ k, k < i.toNat → curLnxt[k]? = some (fd19RstClass (accLr.getD k .undef)))
        (hParse :
          parseLatchesAux aig0Bs hdr0.I hdr0.M hdr0.L 0 s.pos0.toNat #[] #[] =
            parseLatchesAux aig0Bs hdr0.I hdr0.M hdr0.L i.toNat p0.toNat accLn accLr)
      mem
        (bytesMem s.aig0_ptr aig0Bs ⋆ array (t := i32) s.lnxt0 curLnxt ⋆
          Eq ((toFdCtx s).toBytes.At cx) ⋆ R_ar ⋆ R)
      decreasing (hdr0.L - i.toNat)
    · fsteps_nogrp
      ftactic =>
        refine ⟨(lnxt0, #[], #[]), Nat.zero_le _, by simpa [hL0] using hL0Len, rfl, rfl,
          fun _ hk => by simp at hk, rfl, ?_⟩
        framecalc using hm0
    · fsteps_nogrp
      · tactic =>
          have hILt : i.toNat < hdr0.L := by
            have : i.toNat < s.L0.toNat := BitVec.lt_def.mp ‹i < s.L0›
            omega
          have hIBd : s.I0.toNat + 1 + i.toNat < 2 ^ 31 := by
            have hM := hMaxM0'; unfold fdAigerMaxMNat at hM
            have : hdr0.I + hdr0.L ≤ hdr0.M := by omega
            omega
          sym =>
            fcall hLatchRst
            rename_i ok1 pNext cls1 m1 hLT
            fsteps_nogrp
            · ftactic =>
                rename_i pk hpkEq hpkLen hmPost
                obtain ⟨nxt, r, hOne, hCls⟩ := hLT ‹ok1 = true›
                rw [hTake0] at hOne
                have hIAdd : (i + 1).toNat = i.toNat + 1 := by
                  have := s.L0.isLt; c0_bv_omega [hILt, hL0]
                have hPNext :
                    parseLatchesAux aig0Bs hdr0.I hdr0.M hdr0.L 0 s.pos0.toNat #[] #[] =
                      parseLatchesAux aig0Bs hdr0.I hdr0.M hdr0.L (i.toNat + 1) pNext.toNat
                        (accLn.push nxt) (accLr.push r) := by
                  rw [hParse, parseLatchesAux_one_step hILt, ← hI0, hOne]
                have hCurLt : i.toNat < curLnxt.length := by omega
                refine ⟨(pk, accLn.push nxt, accLr.push r),
                  ⟨by rw [hIAdd]; omega,
                   by rw [hpkLen, hLen'],
                   by simp [hAccLn],
                   by simp [hAccLr],
                   ?_,
                   by rw [hIAdd]; exact hPNext,
                   by framecalc using hmPost⟩,
                  by rw [hIAdd]; omega⟩
                intro k hk
                dsimp only at *
                rw [hIAdd] at hk
                rw [hpkEq]
                by_cases hki : k = i.toNat
                · subst hki
                  rw [List.getElem?_set_self hCurLt, hCls, ← hAccLr]
                  simp [Array.getElem_push_eq]
                · have hkLt : k < i.toNat := by omega
                  rw [List.getElem?_set_ne (by omega : i.toNat ≠ k), hPref k hkLt]
                  simp [show k < i.toNat + 1 by omega, Array.getElem_push, hAccLr, hkLt]
            · ftactic =>
                exact hQ false curLnxt _ hLen' (fun h => by cases h)
                  (hFinish curLnxt _ (by framecalc))
      · ftactic =>
          have hIEq : i.toNat = hdr0.L := by
            have : ¬ i.toNat < s.L0.toNat := fun h => ‹¬ i < s.L0› (BitVec.lt_def.mpr h)
            omega
          refine hQ true curLnxt _ hLen' (fun _ => ?_) (hFinish curLnxt _ (by framecalc))
          have hDone : parseLatchesAux aig0Bs hdr0.I hdr0.M hdr0.L 0 s.pos0.toNat #[] #[] =
              some (accLn, accLr, p0.toNat) := by
            rw [hParse, hIEq]; unfold parseLatchesAux; simp
          refine ⟨accLn, accLr, p0.toNat, hDone, ?_⟩
          apply List.ext_getElem
          · simp [hLen']
          · intro k hk1 hk2
            have hkI : k < i.toNat := by omega
            have := hPref k hkI
            simpa [hk1, Array.getD] using this

/-! ## 3. `fd19_check_resets` -/

private def fdRmapWord (rmapBs : List UInt8) (j : BitVec 32) : BitVec 32 :=
  if rmapBs.length == 0 then 2#32 * j else (rd32At rmapBs (16 + 4 * j.toNat)).toBitVec

private theorem rd32LE_eq_of_some {bs : List UInt8} {pos pos' : Nat} {w : UInt32}
    (h : rd32LE bs pos = some (w, pos')) :
    pos + 4 ≤ bs.length ∧ pos' = pos + 4 ∧ w = rd32At bs pos := by
  unfold rd32LE at h
  split at h
  · next hFit =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨hFit, rfl, ?_⟩
    simp [rd32At, List.getD_eq_getElem?_getD,
      show pos < bs.length by omega,
      show pos + 1 < bs.length by omega,
      show pos + 2 < bs.length by omega,
      show pos + 3 < bs.length by omega]
  · cases h

private theorem rd32List_pos_eq {bs : List UInt8} {k pos pos' : Nat}
    {acc arr : Array UInt32}
    (h : rd32List bs k pos acc = some (arr, pos')) :
    pos' = pos + 4 * k := by
  induction k generalizing pos acc with
  | zero =>
    unfold rd32List at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    omega
  | succ k ih =>
    unfold rd32List at h
    rcases hr : rd32LE bs pos with _ | ⟨w, p1⟩
    · simp [hr] at h
    · simp only [hr] at h
      have ⟨_, hp1, _⟩ := rd32LE_eq_of_some hr
      have := ih h
      omega

private theorem u32_eq_of_toBitVec_eq {a b : UInt32} (h : a.toBitVec = b.toBitVec) : a = b := by
  simpa using congrArg UInt32.ofBitVec h

private theorem parseRMapEntriesAux_prefix {bs : List UInt8} {L0 : Nat} :
    ∀ k pos (acc entries : Array RMapEntry) pEnd j,
      parseRMapEntriesAux bs L0 k pos acc = some (entries, pEnd) →
      j < acc.size → entries[j]? = acc[j]? := by
  intro k
  induction k with
  | zero =>
    intro pos acc entries pEnd j h _
    unfold parseRMapEntriesAux at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; rfl
  | succ k ih =>
    intro pos acc entries pEnd j h hj
    unfold parseRMapEntriesAux at h
    rcases hr : rd32LE bs pos with _ | ⟨w, p1⟩; · simp [hr] at h
    simp only [hr] at h
    by_cases hFr : (w == rmapFree) = true
    · simp only [hFr, ↓reduceIte] at h
      exact (ih _ _ _ _ _ h (by simp; omega)).trans
        ((Array.getElem?_push_lt hj).trans (Array.getElem?_eq_getElem hj).symm)
    · simp only [hFr, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hC0 : (w == rmapConst0) = true
      · simp only [hC0, ↓reduceIte] at h
        exact (ih _ _ _ _ _ h (by simp; omega)).trans
          ((Array.getElem?_push_lt hj).trans (Array.getElem?_eq_getElem hj).symm)
      · simp only [hC0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hC1 : (w == rmapConst1) = true
        · simp only [hC1, ↓reduceIte] at h
          exact (ih _ _ _ _ _ h (by simp; omega)).trans
            ((Array.getElem?_push_lt hj).trans (Array.getElem?_eq_getElem hj).symm)
        · simp only [hC1, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · cases h
          · exact (ih _ _ _ _ _ h (by simp; omega)).trans
              ((Array.getElem?_push_lt hj).trans (Array.getElem?_eq_getElem hj).symm)

private theorem parseRMapEntriesAux_at {bs : List UInt8} {L0 : Nat} :
    ∀ k pos acc entries pEnd m,
      parseRMapEntriesAux bs L0 k pos acc = some (entries, pEnd) →
      m < k →
      ∃ (w : BitVec 32),
        pos + 4 * m + 4 ≤ bs.length ∧
        w = (rd32At bs (pos + 4 * m)).toBitVec ∧
        ((w = 0xFFFFFFFE#32 → entries[acc.size + m]? = some (.constVal false)) ∧
         (w = 0xFFFFFFFD#32 → entries[acc.size + m]? = some (.constVal true)) ∧
         (w = 0xFFFFFFFF#32 → entries[acc.size + m]? = some .free) ∧
         (w ≠ 0xFFFFFFFE#32 → w ≠ 0xFFFFFFFD#32 → w ≠ 0xFFFFFFFF#32 →
           (w >>> 1#32).toNat < L0 ∧
           entries[acc.size + m]? =
             some (.goldBit (w >>> 1#32).toNat ((w &&& 1#32) != 0#32)))) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ hm; omega
  | succ k ih =>
    intro pos acc entries pEnd m h hm
    unfold parseRMapEntriesAux at h
    rcases hr : rd32LE bs pos with _ | ⟨wu, p1⟩; · simp [hr] at h
    simp only [hr] at h
    obtain ⟨hLen4, hp1, hwu⟩ := rd32LE_eq_of_some hr
    have hFreeBV : (wu == rmapFree) = true ↔ wu.toBitVec = 0xFFFFFFFF#32 := by
      rw [beq_iff_eq]
      exact ⟨fun he => by rw [he]; rfl, fun he => u32_eq_of_toBitVec_eq he⟩
    have hC0BV : (wu == rmapConst0) = true ↔ wu.toBitVec = 0xFFFFFFFE#32 := by
      rw [beq_iff_eq]
      exact ⟨fun he => by rw [he]; rfl, fun he => u32_eq_of_toBitVec_eq he⟩
    have hC1BV : (wu == rmapConst1) = true ↔ wu.toBitVec = 0xFFFFFFFD#32 := by
      rw [beq_iff_eq]
      exact ⟨fun he => by rw [he]; rfl, fun he => u32_eq_of_toBitVec_eq he⟩
    cases m with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero]
      refine ⟨wu.toBitVec, hLen4, congrArg UInt32.toBitVec hwu, ?_⟩
      by_cases hFr : (wu == rmapFree) = true
      · simp only [hFr, ↓reduceIte] at h
        have hEq := parseRMapEntriesAux_prefix k p1 (acc.push .free) entries pEnd acc.size h
          (by simp)
        rw [Array.getElem?_push_size] at hEq
        have hW : wu.toBitVec = 0xFFFFFFFF#32 := hFreeBV.mp hFr
        refine ⟨fun hc => (by rw [hc] at hW; cases hW),
          fun hc => (by rw [hc] at hW; cases hW), fun _ => hEq,
          fun _ _ hn => absurd hW hn⟩
      · simp only [hFr, Bool.false_eq_true, ↓reduceIte] at h
        have hWNeFr : wu.toBitVec ≠ 0xFFFFFFFF#32 := fun hc => hFr (hFreeBV.mpr hc)
        by_cases hC0 : (wu == rmapConst0) = true
        · simp only [hC0, ↓reduceIte] at h
          have hEq := parseRMapEntriesAux_prefix k p1 (acc.push (.constVal false)) entries pEnd
            acc.size h (by simp)
          rw [Array.getElem?_push_size] at hEq
          have hW : wu.toBitVec = 0xFFFFFFFE#32 := hC0BV.mp hC0
          refine ⟨fun _ => hEq, fun hc => (by rw [hc] at hW; cases hW),
            fun hc => absurd hc hWNeFr, fun hn _ _ => absurd hW hn⟩
        · simp only [hC0, Bool.false_eq_true, ↓reduceIte] at h
          have hWNe0 : wu.toBitVec ≠ 0xFFFFFFFE#32 := fun hc => hC0 (hC0BV.mpr hc)
          by_cases hC1 : (wu == rmapConst1) = true
          · simp only [hC1, ↓reduceIte] at h
            have hEq := parseRMapEntriesAux_prefix k p1 (acc.push (.constVal true)) entries pEnd
              acc.size h (by simp)
            rw [Array.getElem?_push_size] at hEq
            have hW : wu.toBitVec = 0xFFFFFFFD#32 := hC1BV.mp hC1
            refine ⟨fun hc => absurd hc hWNe0, fun _ => hEq,
              fun hc => absurd hc hWNeFr, fun _ hn _ => absurd hW hn⟩
          · simp only [hC1, Bool.false_eq_true, ↓reduceIte] at h
            have hWNe1 : wu.toBitVec ≠ 0xFFFFFFFD#32 := fun hc => hC1 (hC1BV.mpr hc)
            split at h
            · cases h
            · next hLt =>
              have hIdxLt : (wu.toBitVec >>> 1#32).toNat < L0 := by
                have : (wu >>> 1).toNat < L0 := Nat.lt_of_not_le hLt
                simpa [UInt32.toNat_shiftRight] using this
              have hInv : (wu &&& 1 != 0) = ((wu.toBitVec &&& 1#32) != 0#32) := by
                by_cases hb : wu &&& 1 = 0
                · have hb' : wu.toBitVec &&& 1#32 = 0#32 := by
                    simpa using congrArg UInt32.toBitVec hb
                  simp [hb, hb']
                · have hb' : wu.toBitVec &&& 1#32 ≠ 0#32 := fun he =>
                    hb (u32_eq_of_toBitVec_eq (by simpa using he))
                  simp [bne, beq_false_of_ne hb, beq_false_of_ne hb']
              have hEq := parseRMapEntriesAux_prefix k p1
                (acc.push (.goldBit (wu >>> 1).toNat (wu &&& 1 != 0))) entries pEnd
                acc.size h (by simp)
              rw [Array.getElem?_push_size] at hEq
              rw [show (wu >>> 1).toNat = (wu.toBitVec >>> 1#32).toNat by rfl, hInv] at hEq
              refine ⟨fun hc => absurd hc hWNe0, fun hc => absurd hc hWNe1,
                fun hc => absurd hc hWNeFr, fun _ _ _ => ⟨hIdxLt, hEq⟩⟩
    | succ m =>
      have hStep : ∀ newE,
          parseRMapEntriesAux bs L0 k p1 (acc.push newE) = some (entries, pEnd) →
          ∃ w : BitVec 32,
            pos + 4 * (m + 1) + 4 ≤ bs.length ∧
            w = (rd32At bs (pos + 4 * (m + 1))).toBitVec ∧
            ((w = 0xFFFFFFFE#32 → entries[acc.size + (m + 1)]? = some (.constVal false)) ∧
             (w = 0xFFFFFFFD#32 → entries[acc.size + (m + 1)]? = some (.constVal true)) ∧
             (w = 0xFFFFFFFF#32 → entries[acc.size + (m + 1)]? = some .free) ∧
             (w ≠ 0xFFFFFFFE#32 → w ≠ 0xFFFFFFFD#32 → w ≠ 0xFFFFFFFF#32 →
               (w >>> 1#32).toNat < L0 ∧
               entries[acc.size + (m + 1)]? =
                 some (.goldBit (w >>> 1#32).toNat ((w &&& 1#32) != 0#32)))) := by
        intro newE hRec
        obtain ⟨w, hLen', hw', hCases⟩ := ih p1 (acc.push newE) entries pEnd m hRec (by omega)
        have hIdx : (acc.push newE).size + m = acc.size + (m + 1) := by simp; omega
        have hOff : p1 + 4 * m = pos + 4 * (m + 1) := by omega
        rw [hOff] at hLen' hw'
        rw [hIdx] at hCases
        exact ⟨w, hLen', hw', hCases⟩
      by_cases hFr : (wu == rmapFree) = true
      · simp only [hFr, ↓reduceIte] at h; exact hStep _ h
      · simp only [hFr, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hC0 : (wu == rmapConst0) = true
        · simp only [hC0, ↓reduceIte] at h; exact hStep _ h
        · simp only [hC0, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hC1 : (wu == rmapConst1) = true
          · simp only [hC1, ↓reduceIte] at h; exact hStep _ h
          · simp only [hC1, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · cases h
            · exact hStep _ h

private theorem parseRMap_word_spec {rmapBs : List UInt8} {I L0 L1 : Nat} {rm : RMap}
    (hRmap : parseRMap rmapBs I L0 L1 = some rm) (hL1Bd : L1 ≤ fdAigerMaxMNat)
    (j : BitVec 32) (hj : j.toNat < L1) :
    let w := fdRmapWord rmapBs j
    (rmapBs.length ≠ 0 → 16 + 4 * j.toNat + 4 ≤ rmapBs.length) ∧
    ((w = 0xFFFFFFFE#32 → rm.entries[j.toNat]? = some (.constVal false)) ∧
     (w = 0xFFFFFFFD#32 → rm.entries[j.toNat]? = some (.constVal true)) ∧
     (w = 0xFFFFFFFF#32 → rm.entries[j.toNat]? = some .free) ∧
     (w ≠ 0xFFFFFFFE#32 → w ≠ 0xFFFFFFFD#32 → w ≠ 0xFFFFFFFF#32 →
       (w >>> 1#32).toNat < L0 ∧
       rm.entries[j.toNat]? = some (.goldBit (w >>> 1#32).toNat ((w &&& 1#32) != 0#32)))) := by
  unfold parseRMap at hRmap
  by_cases hEmp : rmapBs.isEmpty = true
  · simp only [hEmp, ↓reduceIte] at hRmap
    split at hRmap
    · next hEqL =>
      have hL01 : L0 = L1 := by simpa using hEqL
      simp only [Option.some.injEq] at hRmap
      have hLen0 : rmapBs.length = 0 := by
        cases rmapBs with | nil => rfl | cons => simp at hEmp
      have hW : fdRmapWord rmapBs j = 2#32 * j := by simp [fdRmapWord, hLen0]
      have hEnt : rm.entries[j.toNat]? = some (.goldBit j.toNat false) := by
        rw [← hRmap]; dsimp; simp [hj]
      have hJMax := hL1Bd; unfold fdAigerMaxMNat at hJMax
      have h2J : (2#32 * j).toNat = 2 * j.toNat := by c0_bv_omega [hj]
      have hSh : ((2#32 * j) >>> 1#32).toNat = j.toNat := by
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h2J]
      have hBit : (((2#32 * j) &&& 1#32) != 0#32) = false := by
        have : (2#32 * j) &&& 1#32 = 0#32 := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_and, h2J]
        simp [this]
      have hNe0 : 2#32 * j ≠ 0xFFFFFFFE#32 := by
        intro h; have := congrArg BitVec.toNat h
        have hBd : L1 ≤ 67108862 := hJMax
        rw [h2J, show (0xFFFFFFFE#32 : BitVec 32).toNat = 4294967294 by decide] at this; omega
      have hNe1 : 2#32 * j ≠ 0xFFFFFFFD#32 := by
        intro h; have := congrArg BitVec.toNat h
        have hBd : L1 ≤ 67108862 := hJMax
        rw [h2J, show (0xFFFFFFFD#32 : BitVec 32).toNat = 4294967293 by decide] at this; omega
      have hNeF : 2#32 * j ≠ 0xFFFFFFFF#32 := by
        intro h; have := congrArg BitVec.toNat h
        have hBd : L1 ≤ 67108862 := hJMax
        rw [h2J, show (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 by decide] at this; omega
      refine ⟨fun hn => absurd hLen0 hn, ?_⟩
      rw [hW]
      refine ⟨fun h => absurd h hNe0, fun h => absurd h hNe1, fun h => absurd h hNeF,
        fun _ _ _ => ⟨?_, ?_⟩⟩
      · rw [hSh]; omega
      · rw [hSh, hBit]; exact hEnt
    · cases hRmap
  · simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hRmap
    rcases hr : rd32List rmapBs 4 0 #[] with _ | ⟨hdr, pos1⟩; · simp [hr] at hRmap
    simp only [hr] at hRmap
    have hp1 : pos1 = 16 := by simpa using rd32List_pos_eq hr
    split at hRmap
    · rcases he : parseRMapEntriesAux rmapBs L0 L1 pos1 #[] with _ | ⟨entries, pos2⟩
      · simp [he] at hRmap
      · simp only [he] at hRmap
        split at hRmap
        · cases hRmap
        · split at hRmap
          · simp only [Option.some.injEq] at hRmap
            rw [← hRmap]
            obtain ⟨w, hLen4, hw, hCases⟩ := parseRMapEntriesAux_at L1 pos1 #[] entries pos2 j.toNat
              he hj
            rw [hp1] at hLen4 hw
            simp only [Array.size_empty, Nat.zero_add] at hCases
            have hNonEmpty : rmapBs.length ≠ 0 := by omega
            have hW : fdRmapWord rmapBs j = w := by
              rw [hw]; simp [fdRmapWord, beq_false_of_ne hNonEmpty]
            rw [hW]
            exact ⟨fun _ => hLen4, hCases⟩
          · cases hRmap
    · cases hRmap

private theorem fdRd32At_take4_drop (bs : List UInt8) (k : Nat) :
    fdRd32At ((bs.drop k).take 4) 0 = fdRd32At bs k := by
  have hget : ∀ t, t < 4 → ((bs.drop k).take 4).getD t 0 = bs.getD (k + t) 0 := by
    intro t ht
    simp [List.getD_eq_getElem?_getD, ht]
  simp only [fdRd32At, Nat.zero_add,
    hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega), Nat.add_zero]

private theorem fdRd32At_eq_rd32At (bs : List UInt8) (off : Nat) :
    fdRd32At bs off = rd32At bs off := by
  unfold fdRd32At rd32At
  simp only [List.getD_eq_getElem?_getD]

private theorem array_getD_eq_getElem?_getD {α : Type _} (a : Array α) (i : Nat) (d : α) :
    a.getD i d = (a[i]?).getD d := by
  unfold Array.getD
  by_cases hi : i < a.size <;> simp [hi]

private theorem fd19ResetCompat_push {lr0 accLr1 : Array LatchReset} {rm : RMap}
    {j : Nat} {r : LatchReset}
    (hCompat : Fd19ResetCompatArrays lr0 accLr1 rm j) (hSz : accLr1.size = j)
    (hStep : match rm.entries.getD j .free with
      | .goldBit idx inv => ∃ b, r = .ofBool b ∧ lr0.getD idx .undef = .ofBool (b ^^ inv)
      | .constVal v => r = .ofBool v
      | .free => True) :
    Fd19ResetCompatArrays lr0 (accLr1.push r) rm (j + 1) := by
  intro k hk
  by_cases hkj : k = j
  · subst k
    have hEq : (accLr1.push r).getD j .undef = r := by
      rw [array_getD_eq_getElem?_getD, ← hSz, Array.getElem?_push_size]
      rfl
    simp only [hEq]
    exact hStep
  · have hkLt : k < j := by omega
    have hEq : (accLr1.push r).getD k .undef = accLr1.getD k .undef := by
      rw [array_getD_eq_getElem?_getD, array_getD_eq_getElem?_getD,
        Array.getElem?_push_lt (by omega : k < accLr1.size),
        Array.getElem?_eq_getElem (by omega : k < accLr1.size)]
    simp only [hEq]
    exact hCompat k hkLt

private theorem fd19ResetCompat_gold_step {lr0 : Array LatchReset} {idx : Nat}
    {r : LatchReset} {cls1 gr w : BitVec 32}
    (hCls : cls1 = fd19RstClass r) (hGr : gr = fd19RstClass (lr0.getD idx .undef))
    (hC1 : ¬ (1#32 : BitVec 32).toNat < cls1.toNat)
    (hG1 : ¬ (1#32 : BitVec 32).toNat < gr.toNat)
    (hXor : cls1 ^^^ (w &&& 1#32) = gr) :
    ∃ b, r = .ofBool b ∧ lr0.getD idx .undef = .ofBool (b ^^ (w &&& 1#32 != 0#32)) := by
  have hMod : w &&& 1#32 = 0#32 ∨ w &&& 1#32 = 1#32 := by
    have hLt : (w &&& 1#32).toNat < 2 := by simp [BitVec.toNat_and]; omega
    have : (w &&& 1#32).toNat = 0 ∨ (w &&& 1#32).toNat = 1 := by omega
    rcases this with h0 | h1
    · left; exact BitVec.eq_of_toNat_eq h0
    · right; exact BitVec.eq_of_toNat_eq h1
  rw [hCls] at hC1 hXor
  rw [hGr] at hG1 hXor
  generalize lr0.getD idx .undef = g at hG1 hXor ⊢
  rcases hMod with hM0 | hM1
  · have hBne : (w &&& 1#32 != 0#32) = false := by rw [hM0]; decide
    simp only [hM0] at hXor
    rw [hBne]
    cases r <;> cases g <;>
      simp only [fd19RstClass] at hC1 hG1 hXor <;>
      first
      | exact absurd hC1 (by decide)
      | exact absurd hG1 (by decide)
      | exact absurd hXor (by decide)
      | exact ⟨false, rfl, rfl⟩
      | exact ⟨true, rfl, rfl⟩
  · have hBne : (w &&& 1#32 != 0#32) = true := by rw [hM1]; decide
    simp only [hM1] at hXor
    rw [hBne]
    cases r <;> cases g <;>
      simp only [fd19RstClass] at hC1 hG1 hXor <;>
      first
      | exact absurd hC1 (by decide)
      | exact absurd hG1 (by decide)
      | exact absurd hXor (by decide)
      | exact ⟨false, rfl, rfl⟩
      | exact ⟨true, rfl, rfl⟩

private theorem fd19_check_resets_repack_in (s : FdCtxState) (cx : BitVec 64)
    (aig0Bs aig1Bs rmapBs cec2Bs : List UInt8)
    (piVal r1Latch lnxt0' out0 lnxt1 out1 : List (BitVec 32))
    (R R_ar : Mem 64 → Prop)
    (hAr : ∀ (lnxt0 : List (BitVec 32)) m,
      fdArenaMem s cx cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 m ↔
        (fdCtxMem cx s ⋆ array (t := i32) s.lnxt0 lnxt0 ⋆ R_ar) m)
    (m0 : Mem 64)
    (hm : (bytesMem s.aig0_ptr aig0Bs ⋆
      (bytesMem s.aig1_ptr aig1Bs ⋆
        (bytesMem s.rmap_ptr rmapBs ⋆
          (fdArenaMem s cx cec2Bs piVal r1Latch lnxt0' out0 lnxt1 out1 ⋆ R)))) m0) :
    (bytesMem s.aig1_ptr aig1Bs ⋆ array (t := i32) s.lnxt0 lnxt0' ⋆
      Eq ((toFdCtx s).toBytes.At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆
      bytesMem s.aig0_ptr aig0Bs ⋆ R_ar ⋆ R) m0 := by
  rcases sep_iff.mp hm with ⟨m1, m1', h1, hd1, hm1, hm1'⟩
  rcases sep_iff.mp hm1' with ⟨m2, m2', h2, hd2, hm2, hm2'⟩
  rcases sep_iff.mp hm2' with ⟨m3, m3', h3, hd3, hm3, hm3'⟩
  rcases sep_iff.mp hm3' with ⟨m4, m4', h4, hd4, hm4, hm4'⟩
  have h1' : (bytesMem s.aig0_ptr aig0Bs ⋆
      (bytesMem s.aig1_ptr aig1Bs ⋆
        (bytesMem s.rmap_ptr rmapBs ⋆
          ((fdCtxMem cx s ⋆ array (t := i32) s.lnxt0 lnxt0' ⋆ R_ar) ⋆ R)))) m0 :=
    sep_iff.mpr ⟨m1, m1', h1, hd1, hm1,
      sep_iff.mpr ⟨m2, m2', h2, hd2, hm2,
        sep_iff.mpr ⟨m3, m3', h3, hd3, hm3,
          sep_iff.mpr ⟨m4, m4', h4, hd4, (hAr lnxt0' m4).mp hm4, hm4'⟩⟩⟩⟩
  rw [fdCtxMem_eq_At] at h1'
  framecalc using h1'

private theorem fd19_check_resets_repack_out (s : FdCtxState) (cx : BitVec 64)
    (aig0Bs aig1Bs rmapBs cec2Bs : List UInt8)
    (piVal r1Latch lnxt0' out0 lnxt1 out1 : List (BitVec 32))
    (R R_ar : Mem 64 → Prop)
    (hAr : ∀ (lnxt0 : List (BitVec 32)) m,
      fdArenaMem s cx cec2Bs piVal r1Latch lnxt0 out0 lnxt1 out1 m ↔
        (fdCtxMem cx s ⋆ array (t := i32) s.lnxt0 lnxt0 ⋆ R_ar) m)
    (m' : Mem 64)
    (hm' : (bytesMem s.aig1_ptr aig1Bs ⋆ array (t := i32) s.lnxt0 lnxt0' ⋆
      Eq ((toFdCtx s).toBytes.At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆
      bytesMem s.aig0_ptr aig0Bs ⋆ R_ar ⋆ R) m') :
    (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
      bytesMem s.rmap_ptr rmapBs ⋆
      fdArenaMem s cx cec2Bs piVal r1Latch lnxt0' out0 lnxt1 out1 ⋆ R) m' := by
  rw [← fdCtxMem_eq_At] at hm'
  have h0 : (bytesMem s.aig0_ptr aig0Bs ⋆
      (bytesMem s.aig1_ptr aig1Bs ⋆
        (bytesMem s.rmap_ptr rmapBs ⋆
          ((fdCtxMem cx s ⋆ array (t := i32) s.lnxt0 lnxt0' ⋆ R_ar) ⋆ R)))) m' := by
    framecalc using hm'
  rcases sep_iff.mp h0 with ⟨m1, m1', h1, hd1, hm1, hm1'⟩
  rcases sep_iff.mp hm1' with ⟨m2, m2', h2, hd2, hm2, hm2'⟩
  rcases sep_iff.mp hm2' with ⟨m3, m3', h3, hd3, hm3, hm3'⟩
  rcases sep_iff.mp hm3' with ⟨m4, m4', h4, hd4, hm4, hm4'⟩
  have hOut : (bytesMem s.aig0_ptr aig0Bs ⋆
      (bytesMem s.aig1_ptr aig1Bs ⋆
        (bytesMem s.rmap_ptr rmapBs ⋆
          (fdArenaMem s cx cec2Bs piVal r1Latch lnxt0' out0 lnxt1 out1 ⋆ R)))) m' :=
    sep_iff.mpr ⟨m1, m1', h1, hd1, hm1,
      sep_iff.mpr ⟨m2, m2', h2, hd2, hm2,
        sep_iff.mpr ⟨m3, m3', h3, hd3, hm3,
          sep_iff.mpr ⟨m4, m4', h4, hd4, (hAr lnxt0' m4).mpr hm4, hm4'⟩⟩⟩⟩
  framecalc using hOut

/-- FrameCalc V2 WP soundness for `fd19_check_resets`. -/
public theorem fd19_check_resets_wp (Γ : Env)
    (hRd32 : Γ.Has "fd_rd32" fdRd32Spec)
    (hLatchRst : Γ.Has "fd19_latch_rst" fd19LatchRstSpec)
    (hScanGold : Γ.Has "fd19_scan_gold_resets" fd19ScanGoldResetsSpec) :
    ∀ xs m Q X, fd19CheckResetsSpec xs m Q X → Func.wp Γ fd19_check_resets_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X
    ⟨s, aig0Bs, aig1Bs, rmapBs, cec2Bs, piVal, r1Latch, lnxt0, out0, lnxt1, out1,
      hdr0, hdr1, rm, R, hInit, hm, hQ⟩
  have hInit0 := hInit
  rcases hInit with
    ⟨⟨_, hHdr0⟩, ⟨_, hHdr1⟩, _, _, hRmap, _, _, _, hM0, _, hL0, _, _,
      hM1, hI1, hL1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hL0Len, _, _, _, hLay⟩
  rcases hLay with ⟨hA0L, hA1L, hRmL, _, _, hA0Nw, hA1Nw, hRmNw⟩
  have hHdr1Props := parseAigerHdr19_props hHdr1
  have hMaxM1' : hdr1.M ≤ fdAigerMaxMNat := hHdr1Props.1
  have hSumM1 : hdr1.M = hdr1.I + hdr1.L + hdr1.A := hHdr1Props.2.1
  have hTake1 : aig1Bs.take s.aig1_len.toNat = aig1Bs := by rw [hA1L, List.take_length]
  have hA1L' : s.aig1_len.toNat ≤ aig1Bs.length := Nat.le_of_eq hA1L
  have hM12 : (2#32 * s.M1 + 1#32).toNat = 2 * hdr1.M + 1 := by
    have hM := hMaxM1'; unfold fdAigerMaxMNat at hM; c0_bv_omega [hM1]
  clear hHdr1Props hHdr0 hHdr1 hA0L hA0Nw hM0
  sym =>
    fsteps_nogrp
    fcall hScanGold
    rename_i okScan lnxt0' m0 hL0Len' hScanT
    fsteps_nogrp
    · tactic =>
        obtain ⟨ln0, lr0, p20, hLat0, hLnxt0'⟩ := hScanT ‹okScan = true›
        obtain ⟨R_ar, hAr⟩ := fdArenaMem_split_lnxt0 s cx cec2Bs piVal r1Latch out0 lnxt1 out1
        have hm0 : (bytesMem s.aig1_ptr aig1Bs ⋆ array (t := i32) s.lnxt0 lnxt0' ⋆
            Eq ((toFdCtx s).toBytes.At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆
            bytesMem s.aig0_ptr aig0Bs ⋆ R_ar ⋆ R) m0 :=
          fd19_check_resets_repack_in s cx aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch
            lnxt0' out0 lnxt1 out1 R R_ar hAr m0 hm
        have hFinish : ∀ m',
            (bytesMem s.aig1_ptr aig1Bs ⋆ array (t := i32) s.lnxt0 lnxt0' ⋆
              Eq ((toFdCtx s).toBytes.At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆
              bytesMem s.aig0_ptr aig0Bs ⋆ R_ar ⋆ R) m' →
            (bytesMem s.aig0_ptr aig0Bs ⋆ bytesMem s.aig1_ptr aig1Bs ⋆
              bytesMem s.rmap_ptr rmapBs ⋆
              fdArenaMem s cx cec2Bs piVal r1Latch lnxt0' out0 lnxt1 out1 ⋆ R) m' :=
          fd19_check_resets_repack_out s cx aig0Bs aig1Bs rmapBs cec2Bs piVal r1Latch
            lnxt0' out0 lnxt1 out1 R R_ar hAr
        clear hm hInit0 hScanT hAr hL0 hL0Len hM1
        sym =>
          fsteps_nogrp
          floop (p1 : BitVec 64) (_ok : Bool) (_cls : BitVec 32) (j : BitVec 32)
            ghost (accLn1 : Array UInt32) (accLr1 : Array LatchReset)
            inv
              (hJ : j.toNat ≤ hdr1.L)
              (hAccLn1 : accLn1.size = j.toNat)
              (hAccLr1 : accLr1.size = j.toNat)
              (hCompat : Fd19ResetCompatArrays lr0 accLr1 rm j.toNat)
              (hParse1 :
                parseLatchesAux aig1Bs hdr1.I hdr1.M hdr1.L 0 s.pos1.toNat #[] #[] =
                  parseLatchesAux aig1Bs hdr1.I hdr1.M hdr1.L j.toNat p1.toNat accLn1 accLr1)
            mem
              (bytesMem s.aig1_ptr aig1Bs ⋆ array (t := i32) s.lnxt0 lnxt0' ⋆
                Eq ((toFdCtx s).toBytes.At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆
                bytesMem s.aig0_ptr aig0Bs ⋆ R_ar ⋆ R)
            decreasing (hdr1.L - j.toNat)
          · fsteps_nogrp
            ftactic =>
              refine ⟨(#[], #[]), Nat.zero_le _, rfl, rfl, fun _ hk => by simp at hk, rfl,
                by framecalc⟩
          · fsteps_nogrp
            · tactic =>
                have hJLt : j.toNat < hdr1.L := by
                  have : j.toNat < s.L1.toNat := BitVec.lt_def.mp ‹j < s.L1›; omega
                have hIBd : s.I1.toNat + 1 + j.toNat < 2 ^ 31 := by
                  have hM := hMaxM1'; unfold fdAigerMaxMNat at hM
                  have : hdr1.I + hdr1.L ≤ hdr1.M := by omega
                  omega
                sym =>
                  fcall hLatchRst
                  rename_i ok1 pNext cls1 m1 hLT
                  fsteps_nogrp
                  · tactic =>
                      obtain ⟨nxt, r, hOne, hCls⟩ := hLT ‹ok1 = true›
                      rw [hTake1] at hOne
                      have hL1Bd : hdr1.L ≤ fdAigerMaxMNat := by
                        have := hMaxM1'; omega
                      have hWSpec := parseRMap_word_spec hRmap hL1Bd j hJLt
                      sym =>
                        tactic =>
                          refine wp_join_group (ts := [i32])
                            (fun (w, ()) m' =>
                              w = fdRmapWord rmapBs j ∧
                              (bytesMem s.aig1_ptr aig1Bs ⋆ array (t := i32) s.lnxt0 lnxt0' ⋆
                                Eq ((toFdCtx s).toBytes.At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆
                                bytesMem s.aig0_ptr aig0Bs ⋆ R_ar ⋆ R) m')
                            ?_ (fun _ _ => by
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hRm0 : rmapBs.length = 0 := by
                                      rw [← hRmL, ‹s.rmap_len = 0#64›]; rfl
                                    refine ⟨?_, by framecalc⟩
                                    simp [fdRmapWord, hRm0]
                                · tactic =>
                                    have hRmNe0 : rmapBs.length ≠ 0 := fun hz =>
                                      ‹s.rmap_len ≠ 0#64›
                                        (BitVec.eq_of_toNat_eq (by simp [hRmL, hz]))
                                    have hFit := hWSpec.1 hRmNe0
                                    have hRmPtr : s.rmap_len ≠ 0#64 := ‹s.rmap_len ≠ 0#64›
                                    have hRmNw' := hRmNw.1 hRmPtr
                                    have hmSl : (bytesMem (s.rmap_ptr + BitVec.ofNat 64
                                          (16 + 4 * j.toNat))
                                          ((rmapBs.drop (16 + 4 * j.toNat)).take 4) ⋆
                                        bytesMem s.rmap_ptr (rmapBs.take (16 + 4 * j.toNat)) ⋆
                                        bytesMem (s.rmap_ptr + BitVec.ofNat 64
                                          (16 + 4 * j.toNat + 4))
                                          (rmapBs.drop (16 + 4 * j.toNat + 4)) ⋆
                                        bytesMem s.aig1_ptr aig1Bs ⋆
                                        array (t := i32) s.lnxt0 lnxt0' ⋆
                                        Eq ((toFdCtx s).toBytes.At cx) ⋆
                                        bytesMem s.aig0_ptr aig0Bs ⋆ R_ar ⋆ R) m1 := by
                                      rw [bytesMem_slice s.rmap_ptr rmapBs hFit] at hm
                                      framecalc using hm
                                    have hPtrEq : s.rmap_ptr + 16#64 + 4#64 * BitVec.setWidth 64 j =
                                        s.rmap_ptr + BitVec.ofNat 64 (16 + 4 * j.toNat) := by
                                      have := j.isLt; c0_bv_omega
                                    rw [← hPtrEq] at hmSl
                                    clear hm
                                    sym =>
                                      fcall hRd32 using hmSl
                                      fsteps_nogrp
                                      ftactic =>
                                        rw [hPtrEq] at hmSl
                                        have hmBack : (bytesMem s.aig1_ptr aig1Bs ⋆
                                            array (t := i32) s.lnxt0 lnxt0' ⋆
                                            Eq ((toFdCtx s).toBytes.At cx) ⋆
                                            bytesMem s.rmap_ptr rmapBs ⋆
                                            bytesMem s.aig0_ptr aig0Bs ⋆ R_ar ⋆ R) m1 := by
                                          have hRec : (bytesMem s.aig1_ptr aig1Bs ⋆
                                              array (t := i32) s.lnxt0 lnxt0' ⋆
                                              Eq ((toFdCtx s).toBytes.At cx) ⋆
                                              (bytesMem s.rmap_ptr
                                                  (rmapBs.take (16 + 4 * j.toNat)) ⋆
                                                bytesMem (s.rmap_ptr + BitVec.ofNat 64
                                                  (16 + 4 * j.toNat))
                                                  ((rmapBs.drop (16 + 4 * j.toNat)).take 4) ⋆
                                                bytesMem (s.rmap_ptr + BitVec.ofNat 64
                                                  (16 + 4 * j.toNat + 4))
                                                  (rmapBs.drop (16 + 4 * j.toNat + 4))) ⋆
                                              bytesMem s.aig0_ptr aig0Bs ⋆ R_ar ⋆ R) m1 := by
                                            framecalc using hmSl
                                          rwa [← bytesMem_slice s.rmap_ptr rmapBs hFit] at hRec
                                        refine ⟨?_, hmBack⟩
                                        rw [fdRd32At_take4_drop rmapBs (16 + 4 * j.toNat),
                                          fdRd32At_eq_rd32At]
                                        simp [fdRmapWord, beq_false_of_ne hRmNe0])
                          rintro _ ⟨w, ⟨⟩⟩ m2 ⟨hw, hm2⟩; subst w
                          have hW0 := hWSpec.2.1
                          have hW1 := hWSpec.2.2.1
                          have hWF := hWSpec.2.2.2.1
                          have hWG := hWSpec.2.2.2.2
                          let P_step : PUnit → Mem 64 → Prop := fun () m' =>
                            Fd19ResetCompatArrays lr0 (accLr1.push r) rm (j.toNat + 1) ∧
                            (bytesMem s.aig1_ptr aig1Bs ⋆ array (t := i32) s.lnxt0 lnxt0' ⋆
                              Eq ((toFdCtx s).toBytes.At cx) ⋆ bytesMem s.rmap_ptr rmapBs ⋆
                              bytesMem s.aig0_ptr aig0Bs ⋆ R_ar ⋆ R) m'
                          refine wp_join_group (ts := []) P_step ?_ (fun _ _ => by
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact hQ false lnxt0' _ hL0Len' (fun h => by cases h)
                                    (hFinish _ hm2)
                              · ftactic =>
                                  have hEq0 : fdRmapWord rmapBs j = 0xFFFFFFFE#32 :=
                                    ‹fdRmapWord rmapBs j = 0xFFFFFFFE#32›
                                  have hCls0 : cls1 = 0#32 := ‹cls1 = 0#32›
                                  refine ⟨fd19ResetCompat_push hCompat hAccLr1 ?_, hm2⟩
                                  rw [array_getD_eq_getElem?_getD, hW0 hEq0]
                                  simp only [Option.getD_some]
                                  cases r <;> simp [fd19RstClass] at hCls
                                  · rfl
                                  · simp [hCls0] at hCls
                                  · simp [hCls0] at hCls
                              · tactic =>
                                  refine wp_join_group (ts := []) P_step ?_ (fun _ _ => by
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          exact hQ false lnxt0' _ hL0Len' (fun h => by cases h)
                                            (hFinish _ hm2)
                                      · ftactic =>
                                          have hEq1 : fdRmapWord rmapBs j = 0xFFFFFFFD#32 :=
                                            ‹fdRmapWord rmapBs j = 0xFFFFFFFD#32›
                                          have hCls1 : cls1 = 1#32 := ‹cls1 = 1#32›
                                          refine ⟨fd19ResetCompat_push hCompat hAccLr1 ?_, hm2⟩
                                          rw [array_getD_eq_getElem?_getD, hW1 hEq1]
                                          simp only [Option.getD_some]
                                          cases r <;> simp [fd19RstClass] at hCls
                                          · simp [hCls1] at hCls
                                          · rfl
                                          · simp [hCls1] at hCls
                                      · tactic =>
                                          refine wp_join_group (ts := []) P_step ?_ (fun _ _ => by
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic =>
                                                  exact hQ false lnxt0' _ hL0Len'
                                                    (fun h => by cases h) (hFinish _ hm2)
                                              · ftactic =>
                                                  exact hQ false lnxt0' _ hL0Len'
                                                    (fun h => by cases h) (hFinish _ hm2)
                                              · ftactic =>
                                                  exact hQ false lnxt0' _ hL0Len'
                                                    (fun h => by cases h) (hFinish _ hm2)
                                              · ftactic =>
                                                  have hNe0 : fdRmapWord rmapBs j ≠ 0xFFFFFFFE#32 :=
                                                    ‹¬ fdRmapWord rmapBs j = 0xFFFFFFFE#32›
                                                  have hNe1 : fdRmapWord rmapBs j ≠ 0xFFFFFFFD#32 :=
                                                    ‹¬ fdRmapWord rmapBs j = 0xFFFFFFFD#32›
                                                  have hNeF : fdRmapWord rmapBs j ≠ 0xFFFFFFFF#32 :=
                                                    ‹¬ fdRmapWord rmapBs j = 0xFFFFFFFF#32›
                                                  obtain ⟨hIdxLt, hEnt⟩ := hWG hNe0 hNe1 hNeF
                                                  refine ⟨fd19ResetCompat_push hCompat hAccLr1 ?_,
                                                    hm2⟩
                                                  rw [array_getD_eq_getElem?_getD, hEnt]
                                                  simp only [Option.getD_some]
                                                  have hIdxLen : (fdRmapWord rmapBs j).toNat /
                                                      2 ^ 1 < lnxt0'.length := by
                                                    have hSh : (fdRmapWord rmapBs j).toNat / 2 ^ 1 =
                                                        (fdRmapWord rmapBs j >>> 1#32).toNat := by
                                                      simp [BitVec.toNat_ushiftRight,
                                                        Nat.shiftRight_eq_div_pow]
                                                    rw [hSh, hL0Len']; exact hIdxLt
                                                  have hSome := congrArg
                                                    (fun xs : List (BitVec 32) =>
                                                      xs[(fdRmapWord rmapBs j).toNat / 2 ^ 1]?)
                                                    hLnxt0'
                                                  rw [List.getElem?_eq_getElem hIdxLen,
                                                    List.getElem?_ofFn] at hSome
                                                  simp at hSome
                                                  obtain ⟨hIdxLr0, hGr'⟩ := hSome
                                                  have hGr :
                                                      lnxt0'[(fdRmapWord rmapBs j).toNat / 2 ^ 1] =
                                                        fd19RstClass (lr0.getD
                                                          (fdRmapWord rmapBs j >>> 1#32).toNat
                                                          .undef) := by
                                                    simpa [Array.getD, hIdxLr0,
                                                      BitVec.toNat_ushiftRight,
                                                      Nat.shiftRight_eq_div_pow] using hGr'
                                                  exact fd19ResetCompat_gold_step hCls hGr
                                                    ‹¬ BitVec.toNat 1 < cls1.toNat›
                                                    ‹¬ BitVec.toNat 1 <
                                                      lnxt0'[(fdRmapWord rmapBs j).toNat /
                                                        2 ^ 1].toNat›
                                                    ‹cls1 ^^^ (fdRmapWord rmapBs j &&& 1#32) =
                                                      lnxt0'[(fdRmapWord rmapBs j).toNat / 2 ^ 1]›
                                              · ftactic =>
                                                  have hEqF :
                                                      fdRmapWord rmapBs j = 0xFFFFFFFF#32 :=
                                                    ‹fdRmapWord rmapBs j = 0xFFFFFFFF#32›
                                                  refine ⟨fd19ResetCompat_push hCompat hAccLr1 ?_,
                                                    hm2⟩
                                                  rw [array_getD_eq_getElem?_getD, hWF hEqF]
                                                  trivial)
                                          rintro _ ⟨⟩ m3 ⟨hCompat', hm3⟩
                                          sym =>
                                            fsteps_nogrp
                                            ftactic => exact ⟨hCompat', hm3⟩)
                                  rintro _ ⟨⟩ m3 ⟨hCompat', hm3⟩
                                  sym =>
                                    fsteps_nogrp
                                    ftactic => exact ⟨hCompat', hm3⟩)
                          rintro _ ⟨⟩ m3 ⟨hCompat', hm3⟩
                          sym =>
                            fsteps_nogrp
                            ftactic =>
                              have hJAdd : (j + 1).toNat = j.toNat + 1 := by
                                have := s.L1.isLt; c0_bv_omega [hJLt, hL1]
                              have hP1Next :
                                  parseLatchesAux aig1Bs hdr1.I hdr1.M hdr1.L 0 s.pos1.toNat
                                    #[] #[] =
                                    parseLatchesAux aig1Bs hdr1.I hdr1.M hdr1.L
                                      (j.toNat + 1) pNext.toNat
                                      (accLn1.push nxt) (accLr1.push r) := by
                                rw [hParse1, parseLatchesAux_one_step hJLt, ← hI1, hOne]
                              refine ⟨(accLn1.push nxt, accLr1.push r),
                                ⟨by rw [hJAdd]; omega,
                                 by simp [hAccLn1],
                                 by simp [hAccLr1],
                                 by rw [hJAdd]; exact hCompat',
                                 by rw [hJAdd]; exact hP1Next,
                                 hm3⟩,
                                by rw [hJAdd]; omega⟩
                  · ftactic =>
                      exact hQ false lnxt0' _ hL0Len' (fun h => by cases h)
                        (hFinish _ (by framecalc))
            · ftactic =>
                have hJEq : j.toNat = hdr1.L := by
                  have : ¬ j.toNat < s.L1.toNat := fun h => ‹¬ j < s.L1› (BitVec.lt_def.mpr h)
                  omega
                refine hQ true lnxt0' _ hL0Len' (fun _ => ?_) (hFinish _ (by framecalc))
                have hDone1 : parseLatchesAux aig1Bs hdr1.I hdr1.M hdr1.L 0 s.pos1.toNat #[] #[] =
                    some (accLn1, accLr1, p1.toNat) := by
                  rw [hParse1, hJEq]; unfold parseLatchesAux; simp
                exact ⟨ln0, lr0, p20, accLn1, accLr1, p1.toNat, hLat0, hDone1,
                  by simpa [hJEq] using hCompat⟩
    · ftactic =>
        exact hQ false lnxt0' m0 hL0Len' (fun h => by cases h) (by framecalc)

end LeanQbe.T.Examples.Cec.FrontDoor19.Proofs
