/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Header
public import LeanQbe.T.Examples.Cec.FrontDoor19.Spec.Header
public import LeanQbe.T.Examples.Cec.Witness.Src.ParseAig
public import LeanQbe.T.Examples.Cec.Witness.Spec.Stages
public import LeanQbe.T.Examples.Cec.Witness.Proofs.Common
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.Arith

/-!
# WP Soundness Proofs for `wc_init`, `wc_parse_hdr`, and `wc_layout` (`InitLayout.lean`)

Proves `wc_init_wp`, `wc_parse_hdr_wp`, and `wc_layout_wp`
(`set_option framecalc.check true`, `<= std3`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Witness.Proofs

open LeanQbe.T
open LeanQbe.T.ProofKit
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.FrontDoor.Spec (align8Nat fdPchSpec fdPnumSpec)
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec (fd19HdrTailSpec)
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs (fd19_aig_hdr_check_iff)
open LeanQbe.T.Examples.Cec.Witness.Src.ParseAig
open LeanQbe.T.Examples.Cec.Witness.Spec

/-! ## 1. Arithmetic & Header Helpers -/

private theorem bv64_no_wrap_of_not_lt {a b : BitVec 64} (h : ¬ a + b < a) :
    a.toNat + b.toNat < 2 ^ 64 := by
  have ha := a.isLt; have hb := b.isLt
  rw [BitVec.lt_def, BitVec.toNat_add] at h
  by_cases hsum : a.toNat + b.toNat < 2 ^ 64
  · exact hsum
  · exfalso; apply h
    rw [show (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 from by omega]
    omega

private theorem bv64_mod8_zero_of_and7 {a : BitVec 64} (h : (a &&& 7#64) = 0#64) :
    a.toNat % 8 = 0 := by
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at h1
  have h7 : (7 : Nat) % 2 ^ 64 = 7 := by decide
  have h0 : (0 : Nat) % 2 ^ 64 = 0 := rfl
  rw [h7, h0] at h1
  have hmod : a.toNat &&& 7 = a.toNat % 8 := by
    have := Nat.and_two_pow_sub_one_eq_mod a.toNat 3
    simpa using this
  omega

private theorem parseCh_bv_some {bs : List UInt8} (c : UInt8) {p : BitVec 64} {ok : Bool}
    {p' : BitVec 64} {cb : BitVec 8}
    (h : ok = true → parseCh bs p.toNat ⟨cb⟩ = some p'.toNat)
    (hok : ok = true) (hc : cb = c.toBitVec := by decide) :
    parseCh bs p.toNat c = some p'.toNat := by
  simpa [hc] using h hok

private theorem parseCh0_bv_some {bs : List UInt8} (c : UInt8) {ok : Bool} {p' : BitVec 64}
    {cb : BitVec 8}
    (h : ok = true → parseCh bs (0#64).toNat ⟨cb⟩ = some p'.toNat)
    (hok : ok = true) (hc : cb = c.toBitVec := by decide) :
    parseCh bs 0 c = some p'.toNat := by
  simpa [hc] using h hok

private theorem parseAigerHdr19_of_parts {bs : List UInt8} {M I L O A : BitVec 32}
    {p13 pEnd : Nat} {fields : List Nat}
    (hPfx : parseAigerHdrPrefix bs = some (M.toNat, I.toNat, L.toNat, O.toNat, A.toNat, p13))
    (hTail : parseHdr19Tail bs p13 4 [] = some (fields, pEnd))
    (hMax : M.toNat ≤ aigerMaxM) (hSum : M.toNat = I.toNat + L.toNat + A.toNat) :
    parseAigerHdr19 bs = some ({
      M := M.toNat, I := I.toNat, L := L.toNat, O := O.toNat, A := A.toNat
      B := fields.getD 0 0, C := fields.getD 1 0
      J := fields.getD 2 0, F := fields.getD 3 0
      nFields := 5 + fields.length
    }, pEnd) := by
  unfold parseAigerHdr19
  simp only [bind, Option.bind]
  rw [hPfx]; dsimp only
  rw [hTail]; dsimp only
  have hCond : (decide (M.toNat ≤ aigerMaxM) && M.toNat == I.toNat + L.toNat + A.toNat) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨hMax, hSum⟩
  simp [hCond]

private theorem align8Nat_le_add7 (n : Nat) : align8Nat n ≤ n + 7 := by
  unfold align8Nat; omega

/-! ## 2. `wc_init_wp` -/

/-- FrameCalc V2 WP soundness for `wc_init`. -/
public theorem wc_init_wp (Γ : Env) :
    ∀ xs m Q X, wcInitSpec xs m Q X → Func.wp Γ wc_init_body xs m Q X := by
  rintro ⟨descPtr, ⟨⟩⟩ m Q X ⟨d, workBs, R, hDescNz, hWorkLen, hm, hQ⟩
  simp only [witDescMem_eq_At] at hm hQ
  sym =>
    fsteps_nogrp
    all_goals
      try (ftactic => first
        | (intro _; exact ⟨workBs, hWorkLen, hm⟩)
        | (intro h; exact absurd rfl h))
    tactic =>
      have hANz : d.aig_ptr ≠ 0#64 := ‹_›
      have hWNz : d.wit_ptr ≠ 0#64 := ‹_›
      have hWkNz : d.work_ptr ≠ 0#64 := ‹_›
      have hMod8 : d.work_ptr.toNat % 8 = 0 := bv64_mod8_zero_of_and7 ‹_›
      have hCap : wcCtxBytesNat ≤ d.work_cap.toNat := by
        have hNlt : ¬ d.work_cap < 168#64 := ‹_›
        rw [BitVec.lt_def] at hNlt
        change ¬ d.work_cap.toNat < wcCtxBytesNat at hNlt
        omega
      have hAigNw : d.aig_ptr.toNat + d.aig_len.toNat < 2 ^ 64 :=
        bv64_no_wrap_of_not_lt ‹_›
      have hWitNw : d.wit_ptr.toNat + d.wit_len.toNat < 2 ^ 64 :=
        bv64_no_wrap_of_not_lt ‹_›
      have hWkNw : d.work_ptr.toNat + d.work_cap.toNat < 2 ^ 64 :=
        bv64_no_wrap_of_not_lt ‹_›
      have hmReg : (region d.work_ptr wcCtxBytesNat ⋆
          (region (d.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
            (d.work_cap.toNat - wcCtxBytesNat) ⋆
            Eq ((toWitDesc d).At descPtr) ⋆ R)) m := by
        have hm1 : (bytesMem d.work_ptr workBs ⋆ (Eq ((toWitDesc d).At descPtr) ⋆ R)) m := by
          framecalc using hm
        rcases sep_iff.mp hm1 with ⟨mW, mRest, hun, hd, hW, hRest⟩
        have hRegAll : region d.work_ptr d.work_cap.toNat mW :=
          bytesMem_to_region_len hWorkLen (by omega) hW
        have hSplit : region d.work_ptr d.work_cap.toNat =
            region d.work_ptr wcCtxBytesNat ⋆
            region (d.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
              (d.work_cap.toNat - wcCtxBytesNat) := by
          have h := region_split (a := d.work_ptr) (n1 := wcCtxBytesNat)
            (n2 := d.work_cap.toNat - wcCtxBytesNat) (by omega)
          rwa [show wcCtxBytesNat + (d.work_cap.toNat - wcCtxBytesNat) =
            d.work_cap.toNat from by omega] at h
        rw [hSplit] at hRegAll
        have hJoin := sep_iff.mpr ⟨mW, mRest, hun, hd, hRegAll, hRest⟩
        framecalc using hJoin
      obtain ⟨s0, hm0⟩ := region_to_wcCtxMem_frame hmReg
      rw [wcCtxMem_eq_At] at hm0
      clear hm hmReg
      sym =>
        fsteps_nogrp
        · ftactic => intro h; exact absurd h hWkNz
        · ftactic =>
            intro _
            let s1 : WcCtxState := {
              s0 with
              aig_ptr := d.aig_ptr, aig_len := d.aig_len, aig_pos := 0#64
              wit_ptr := d.wit_ptr, wit_len := d.wit_len, wit_pos := 0#64
              work_ptr := d.work_ptr, work_cap := d.work_cap
            }
            refine ⟨rfl, hANz, hWNz, hWkNz, hMod8, hCap, hAigNw, hWitNw, hWkNw,
              s1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
            rw [wcCtxMem_eq_At]
            have hEq : toWcCtx s1 =
                ((((((((toWcCtx s0).set_aig_ptr d.aig_ptr).set_aig_len d.aig_len).set_aig_pos
                  0#64).set_wit_ptr d.wit_ptr).set_wit_len d.wit_len).set_wit_pos
                    0#64).set_work_ptr d.work_ptr).set_work_cap d.work_cap := rfl
            rw [hEq]
            framecalc

/-! ## 3. `wc_parse_hdr_wp` -/

private theorem bv32_ofNat_eq {x : BitVec 32} {n : Nat} (h : x.toNat = n) :
    BitVec.ofNat 32 n = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt x.isLt]

private theorem wc_parse_hdr_finish {cx : BitVec 64} {s : WcCtxState} {aigBs : List UInt8}
    {R : Mem 64 → Prop} {Q : Post [.bool]} {mEnd : Mem 64}
    {mV iV lV oV aV bV cV jV fV nbad : BitVec 32} {p13 pEndB pEndF : BitVec 64}
    {fieldsB : List Nat}
    (hQ : ∀ (ok : Bool) (s' : WcCtxState) m',
      (ok = true →
        ∃ (hdr : AigerHdr19) (p1 : Nat),
          parseAigerHdr19 aigBs = some (hdr, p1) ∧
          s' = { s with
            M := BitVec.ofNat 32 hdr.M, I := BitVec.ofNat 32 hdr.I, L := BitVec.ofNat 32 hdr.L
            O := BitVec.ofNat 32 hdr.O, A := BitVec.ofNat 32 hdr.A
            B := BitVec.ofNat 32 hdr.B, C := BitVec.ofNat 32 hdr.C
            J := BitVec.ofNat 32 hdr.J, F := BitVec.ofNat 32 hdr.F
            n_bad := BitVec.ofNat 32 (if hdr.B = 0 then hdr.O else hdr.B)
            aig_pos := BitVec.ofNat 64 p1 } ∧
          WcHdrMatch s' hdr ∧ s'.aig_pos.toNat = p1) →
      (ok = false → s' = s) →
      (Eq ((toWcCtx s').At cx) ⋆ bytesMem s.aig_ptr aigBs ⋆ R) m' → Q (ok, ()) m')
    (hPfx : parseAigerHdrPrefix aigBs =
      some (mV.toNat, iV.toNat, lV.toNat, oV.toNat, aV.toNat, p13.toNat))
    (hTailB : parseHdr19Tail aigBs p13.toNat 4 [] = some (fieldsB, pEndB.toNat))
    (hbEq : bV.toNat = fieldsB.getD 0 0) (hcEq : cV.toNat = fieldsB.getD 1 0)
    (hjEq : jV.toNat = fieldsB.getD 2 0) (hfEq : fV.toNat = fieldsB.getD 3 0)
    (hPEq : pEndB.toNat = pEndF.toNat)
    (hMax : mV.toNat ≤ aigerMaxM) (hSum : mV.toNat = iV.toNat + lV.toNat + aV.toNat)
    (hNbad : nbad = if bV = 0#32 then oV else bV)
    (hmEnd :
      (Eq ((toWcCtx {
        s with
        M := mV, I := iV, L := lV, O := oV, A := aV
        B := bV, C := cV, J := jV, F := fV
        n_bad := nbad, aig_pos := pEndF
      }).At cx) ⋆ bytesMem s.aig_ptr aigBs ⋆ R) mEnd) :
    Q (true, ()) mEnd := by
  have hHdr := parseAigerHdr19_of_parts hPfx hTailB hMax hSum
  let hdr : AigerHdr19 := {
    M := mV.toNat, I := iV.toNat, L := lV.toNat, O := oV.toNat, A := aV.toNat
    B := fieldsB.getD 0 0, C := fieldsB.getD 1 0
    J := fieldsB.getD 2 0, F := fieldsB.getD 3 0
    nFields := 5 + fieldsB.length
  }
  have hBV_M : BitVec.ofNat 32 hdr.M = mV := bv32_ofNat_eq rfl
  have hBV_I : BitVec.ofNat 32 hdr.I = iV := bv32_ofNat_eq rfl
  have hBV_L : BitVec.ofNat 32 hdr.L = lV := bv32_ofNat_eq rfl
  have hBV_O : BitVec.ofNat 32 hdr.O = oV := bv32_ofNat_eq rfl
  have hBV_A : BitVec.ofNat 32 hdr.A = aV := bv32_ofNat_eq rfl
  have hBV_B : BitVec.ofNat 32 hdr.B = bV := bv32_ofNat_eq hbEq
  have hBV_C : BitVec.ofNat 32 hdr.C = cV := bv32_ofNat_eq hcEq
  have hBV_J : BitVec.ofNat 32 hdr.J = jV := bv32_ofNat_eq hjEq
  have hBV_F : BitVec.ofNat 32 hdr.F = fV := bv32_ofNat_eq hfEq
  have hBV_p : BitVec.ofNat 64 pEndB.toNat = pEndF := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, hPEq, Nat.mod_eq_of_lt pEndF.isLt]
  have hNbadBv : nbad = BitVec.ofNat 32 (if hdr.B = 0 then hdr.O else hdr.B) := by
    rw [hNbad]
    by_cases hb0 : bV = 0#32
    · subst hb0
      have hB0 : hdr.B = 0 := by change fieldsB.getD 0 0 = 0; rw [← hbEq]; rfl
      simp [hB0, hBV_O]
    · have hBne : hdr.B ≠ 0 := by
        intro h0; apply hb0; apply BitVec.eq_of_toNat_eq
        change bV.toNat = 0; rw [hbEq]; exact h0
      simp [hb0, hBne, hBV_B]
  have hNbadNat : nbad.toNat = if hdr.B = 0 then hdr.O else hdr.B := by
    rw [hNbad]
    by_cases hb0 : bV = 0#32
    · subst hb0
      have hB0 : hdr.B = 0 := by change fieldsB.getD 0 0 = 0; rw [← hbEq]; rfl
      simp only [↓reduceIte]; rw [hB0]; rfl
    · have hBne : hdr.B ≠ 0 := by
        intro h0; apply hb0; apply BitVec.eq_of_toNat_eq
        change bV.toNat = 0; rw [hbEq]; exact h0
      simp only [hb0, hBne, ↓reduceIte]; exact hbEq
  let s' : WcCtxState := {
    s with
    M := mV, I := iV, L := lV, O := oV, A := aV
    B := bV, C := cV, J := jV, F := fV
    n_bad := nbad, aig_pos := pEndF
  }
  refine hQ true s' mEnd (fun _ => ⟨hdr, pEndB.toNat, hHdr, ?_, ?_, hPEq.symm⟩)
    (fun h => by cases h) hmEnd
  · simp [s', hBV_M, hBV_I, hBV_L, hBV_O, hBV_A, hBV_B, hBV_C, hBV_J, hBV_F, hNbadBv, hBV_p]
  · exact ⟨rfl, rfl, rfl, rfl, rfl, hbEq, hcEq, hjEq, hfEq, hNbadNat, hMax, hSum⟩

/-- FrameCalc V2 WP soundness for `wc_parse_hdr`. -/
public theorem wc_parse_hdr_wp (Γ : Env)
    (hPch : Γ.Has "fd_pch" fdPchSpec) (hPnum : Γ.Has "fd_pnum" fdPnumSpec)
    (hTail : Γ.Has "fd19_hdr_tail" fd19HdrTailSpec) :
    ∀ xs m Q X, wcParseHdrSpec xs m Q X → Func.wp Γ wc_parse_hdr_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, aigBs, R, hLen, hNw, hm, hQ⟩
  have hTake : aigBs.take s.aig_len.toNat = aigBs := by rw [hLen]; exact List.take_length
  simp only [wcCtxMem_eq_At] at hm hQ
  sym =>
    fsteps_nogrp
    fcall hPch; rename_i ok0 p1 h0T _; fsteps_nogrp
    · fcall hPch; rename_i ok1 p2 h1T _; fsteps_nogrp
      · fcall hPch; rename_i ok2 p3 h2T _; fsteps_nogrp
        · fcall hPch; rename_i ok3 p4 h3T _; fsteps_nogrp
          · fcall hPnum; rename_i ok4 p5 mV h4T _; fsteps_nogrp
            · fcall hPch; rename_i ok5 p6 h5T _; fsteps_nogrp
              · fcall hPnum; rename_i ok6 p7 iV h6T _; fsteps_nogrp
                · fcall hPch; rename_i ok7 p8 h7T _; fsteps_nogrp
                  · fcall hPnum; rename_i ok8 p9 lV h8T _; fsteps_nogrp
                    · fcall hPch; rename_i ok9 p10 h9T _; fsteps_nogrp
                      · fcall hPnum; rename_i ok10 p11 oV h10T _; fsteps_nogrp
                        · fcall hPch; rename_i ok11 p12 h11T _; fsteps_nogrp
                          · fcall hPnum; rename_i ok12 p13 aV h12T _; fsteps_nogrp
                            · fcall hTail; rename_i okB pEndB bV mB hBT _; fsteps_nogrp
                              · fcall hTail; rename_i okC pEndC cV mC hCT _; fsteps_nogrp
                                · fcall hTail; rename_i okJ pEndJ jV mJ hJT _; fsteps_nogrp
                                  · fcall hTail; rename_i okF pEndF fV mF hFT _; fsteps_nogrp
                                    · ftactic =>
                                        exact hQ false s mF (fun h => by cases h) (fun _ => rfl)
                                          (by framecalc)
                                    · ftactic =>
                                        exact hQ false s mF (fun h => by cases h) (fun _ => rfl)
                                          (by framecalc)
                                    · fsteps
                                      · ftactic =>
                                          obtain ⟨fieldsB, hTailB, hbEq⟩ := hBT ‹okB = true›
                                          obtain ⟨fieldsC, hTailC, hcEq⟩ := hCT ‹okC = true›
                                          obtain ⟨fieldsJ, hTailJ, hjEq⟩ := hJT ‹okJ = true›
                                          obtain ⟨fieldsF, hTailF, hfEq⟩ := hFT ‹okF = true›
                                          rw [hTake] at hTailB hTailC hTailJ hTailF
                                          rw [hTailB, Option.some.injEq, Prod.mk.injEq] at hTailC
                                          rcases hTailC with ⟨rfl, _⟩
                                          rw [hTailB, Option.some.injEq, Prod.mk.injEq] at hTailJ
                                          rcases hTailJ with ⟨rfl, _⟩
                                          rw [hTailB, Option.some.injEq, Prod.mk.injEq] at hTailF
                                          rcases hTailF with ⟨rfl, hPEq⟩
                                          have hPfx : parseAigerHdrPrefix aigBs =
                                              some (mV.toNat, iV.toNat, lV.toNat, oV.toNat,
                                                aV.toNat, p13.toNat) := by
                                            have c0 := parseCh0_bv_some 97 h0T ‹ok0 = true›
                                            have c1 := parseCh_bv_some 105 h1T ‹ok1 = true›
                                            have c2 := parseCh_bv_some 103 h2T ‹ok2 = true›
                                            have c3 := parseCh_bv_some 32 h3T ‹ok3 = true›
                                            have d4 := h4T ‹ok4 = true›
                                            have c5 := parseCh_bv_some 32 h5T ‹ok5 = true›
                                            have d6 := h6T ‹ok6 = true›
                                            have c7 := parseCh_bv_some 32 h7T ‹ok7 = true›
                                            have d8 := h8T ‹ok8 = true›
                                            have c9 := parseCh_bv_some 32 h9T ‹ok9 = true›
                                            have d10 := h10T ‹ok10 = true›
                                            have c11 := parseCh_bv_some 32 h11T ‹ok11 = true›
                                            have d12 := h12T ‹ok12 = true›
                                            rw [hTake] at c0 c1 c2 c3 d4 c5 d6 c7 d8 c9 d10 c11 d12
                                            unfold parseAigerHdrPrefix
                                            simp only [bind, Option.bind]
                                            rw [c0]; dsimp only; rw [c1]; dsimp only
                                            rw [c2]; dsimp only; rw [c3]; dsimp only
                                            rw [d4]; dsimp only; rw [c5]; dsimp only
                                            rw [d6]; dsimp only; rw [c7]; dsimp only
                                            rw [d8]; dsimp only; rw [c9]; dsimp only
                                            rw [d10]; dsimp only; rw [c11]; dsimp only
                                            rw [d12]; rfl
                                          have hMS : mV.toNat ≤ aigerMaxM ∧
                                              mV.toNat = iV.toNat + lV.toNat + aV.toNat :=
                                            (fd19_aig_hdr_check_iff mV iV lV aV).mp ⟨‹_›, ‹_›⟩
                                          apply wc_parse_hdr_finish (nbad := oV) hQ hPfx hTailB
                                            hbEq hcEq hjEq hfEq hPEq hMS.1 hMS.2
                                            (by
                                              simp only [show bV = 0#32 from ‹bV = 0›, ↓reduceIte])
                                          have hEq : toWcCtx {
                                              s with
                                              M := mV, I := iV, L := lV, O := oV, A := aV
                                              B := bV, C := cV, J := jV, F := fV
                                              n_bad := oV, aig_pos := pEndF } =
                                              (((((((((((toWcCtx s).set_M mV).set_I iV).set_L
                                                lV).set_O oV).set_A aV).set_B bV).set_C cV).set_J
                                                jV).set_F fV).set_n_bad oV).set_aig_pos pEndF := rfl
                                          rw [hEq]; framecalc
                                      · ftactic =>
                                          obtain ⟨fieldsB, hTailB, hbEq⟩ := hBT ‹okB = true›
                                          obtain ⟨fieldsC, hTailC, hcEq⟩ := hCT ‹okC = true›
                                          obtain ⟨fieldsJ, hTailJ, hjEq⟩ := hJT ‹okJ = true›
                                          obtain ⟨fieldsF, hTailF, hfEq⟩ := hFT ‹okF = true›
                                          rw [hTake] at hTailB hTailC hTailJ hTailF
                                          rw [hTailB, Option.some.injEq, Prod.mk.injEq] at hTailC
                                          rcases hTailC with ⟨rfl, _⟩
                                          rw [hTailB, Option.some.injEq, Prod.mk.injEq] at hTailJ
                                          rcases hTailJ with ⟨rfl, _⟩
                                          rw [hTailB, Option.some.injEq, Prod.mk.injEq] at hTailF
                                          rcases hTailF with ⟨rfl, hPEq⟩
                                          have hPfx : parseAigerHdrPrefix aigBs =
                                              some (mV.toNat, iV.toNat, lV.toNat, oV.toNat,
                                                aV.toNat, p13.toNat) := by
                                            have c0 := parseCh0_bv_some 97 h0T ‹ok0 = true›
                                            have c1 := parseCh_bv_some 105 h1T ‹ok1 = true›
                                            have c2 := parseCh_bv_some 103 h2T ‹ok2 = true›
                                            have c3 := parseCh_bv_some 32 h3T ‹ok3 = true›
                                            have d4 := h4T ‹ok4 = true›
                                            have c5 := parseCh_bv_some 32 h5T ‹ok5 = true›
                                            have d6 := h6T ‹ok6 = true›
                                            have c7 := parseCh_bv_some 32 h7T ‹ok7 = true›
                                            have d8 := h8T ‹ok8 = true›
                                            have c9 := parseCh_bv_some 32 h9T ‹ok9 = true›
                                            have d10 := h10T ‹ok10 = true›
                                            have c11 := parseCh_bv_some 32 h11T ‹ok11 = true›
                                            have d12 := h12T ‹ok12 = true›
                                            rw [hTake] at c0 c1 c2 c3 d4 c5 d6 c7 d8 c9 d10 c11 d12
                                            unfold parseAigerHdrPrefix
                                            simp only [bind, Option.bind]
                                            rw [c0]; dsimp only; rw [c1]; dsimp only
                                            rw [c2]; dsimp only; rw [c3]; dsimp only
                                            rw [d4]; dsimp only; rw [c5]; dsimp only
                                            rw [d6]; dsimp only; rw [c7]; dsimp only
                                            rw [d8]; dsimp only; rw [c9]; dsimp only
                                            rw [d10]; dsimp only; rw [c11]; dsimp only
                                            rw [d12]; rfl
                                          have hMS : mV.toNat ≤ aigerMaxM ∧
                                              mV.toNat = iV.toNat + lV.toNat + aV.toNat :=
                                            (fd19_aig_hdr_check_iff mV iV lV aV).mp ⟨‹_›, ‹_›⟩
                                          apply wc_parse_hdr_finish (nbad := bV) hQ hPfx hTailB
                                            hbEq hcEq hjEq hfEq hPEq hMS.1 hMS.2
                                            (by
                                              simp only [show bV ≠ 0#32 from ‹¬bV = 0›, ↓reduceIte])
                                          have hEq : toWcCtx {
                                              s with
                                              M := mV, I := iV, L := lV, O := oV, A := aV
                                              B := bV, C := cV, J := jV, F := fV
                                              n_bad := bV, aig_pos := pEndF } =
                                              (((((((((((toWcCtx s).set_M mV).set_I iV).set_L
                                                lV).set_O oV).set_A aV).set_B bV).set_C cV).set_J
                                                jV).set_F fV).set_n_bad bV).set_aig_pos pEndF := rfl
                                          rw [hEq]; framecalc
                                    · ftactic =>
                                        exact hQ false s mF (fun h => by cases h) (fun _ => rfl)
                                          (by framecalc)
                                  · ftactic =>
                                      exact hQ false s mJ (fun h => by cases h) (fun _ => rfl)
                                        (by framecalc)
                                · ftactic =>
                                    exact hQ false s mC (fun h => by cases h) (fun _ => rfl)
                                      (by framecalc)
                              · ftactic =>
                                  exact hQ false s mB (fun h => by cases h) (fun _ => rfl)
                                    (by framecalc)
                            · ftactic =>
                                exact hQ false s _ (fun h => by cases h) (fun _ => rfl)
                                  (by framecalc)
                          · ftactic =>
                              exact hQ false s _ (fun h => by cases h) (fun _ => rfl) (by framecalc)
                        · ftactic =>
                            exact hQ false s _ (fun h => by cases h) (fun _ => rfl) (by framecalc)
                      · ftactic =>
                          exact hQ false s _ (fun h => by cases h) (fun _ => rfl) (by framecalc)
                    · ftactic =>
                        exact hQ false s _ (fun h => by cases h) (fun _ => rfl) (by framecalc)
                  · ftactic =>
                      exact hQ false s _ (fun h => by cases h) (fun _ => rfl) (by framecalc)
                · ftactic =>
                    exact hQ false s _ (fun h => by cases h) (fun _ => rfl) (by framecalc)
              · ftactic =>
                  exact hQ false s _ (fun h => by cases h) (fun _ => rfl) (by framecalc)
            · ftactic =>
                exact hQ false s _ (fun h => by cases h) (fun _ => rfl) (by framecalc)
          · ftactic =>
              exact hQ false s _ (fun h => by cases h) (fun _ => rfl) (by framecalc)
        · ftactic =>
            exact hQ false s _ (fun h => by cases h) (fun _ => rfl) (by framecalc)
      · ftactic =>
          exact hQ false s _ (fun h => by cases h) (fun _ => rfl) (by framecalc)
    · ftactic =>
        exact hQ false s _ (fun h => by cases h) (fun _ => rfl) (by framecalc)

/-! ## 4. `wc_layout_wp` -/

private theorem wc_layout_ok_of_mem {s s' : WcCtxState} {R : Mem 64 → Prop} {m' : Mem 64}
    (hPres : WcLayoutPreserves s' s) (hPtrs : WcArenaPtrs s')
    (hm' : (wcCtxMem s'.work_ptr s' ⋆
      region (s'.work_ptr + BitVec.ofNat 64 wcCtxBytesNat)
        (s'.work_cap.toNat - wcCtxBytesNat) ⋆ R) m') :
    ∃ s' lnxt lrst bad cons ands val st,
      WcLayoutPreserves s' s ∧ WcArenaPtrs s' ∧
        lnxt.length = s.L.toNat ∧ lrst.length = s.L.toNat ∧
        bad.length = s.n_bad.toNat ∧ cons.length = s.C.toNat ∧
        ands.length = 2 * s.A.toNat ∧ val.length = s.M.toNat + 1 ∧
        st.length = s.L.toNat ∧ (wcArenaMem s' lnxt lrst bad cons ands val st ⋆ R) m' := by
  obtain ⟨lnxt, lrst, bad, cons, ands, val, st, h1, h2, h3, h4, h5, h6, h7, hArena⟩ :=
    wcArenaMem_of_region hPtrs hm'
  rcases hPres with
    ⟨h1p, h2p, h3p, h4p, h5p, h6p, h7p, h8p, hM, hI, hL, hO, hA, hB, hC, hJ, hF, hNb⟩
  exact ⟨s', lnxt, lrst, bad, cons, ands, val, st,
    ⟨h1p, h2p, h3p, h4p, h5p, h6p, h7p, h8p, hM, hI, hL, hO, hA, hB, hC, hJ, hF, hNb⟩, hPtrs,
    hL ▸ h1, hL ▸ h2, hNb ▸ h3, hC ▸ h4, hA ▸ h5, hM ▸ h6, hL ▸ h7, hArena⟩

/-- FrameCalc V2 WP soundness for `wc_layout`. -/
public theorem wc_layout_wp (Γ : Env) :
    ∀ xs m Q X, wcLayoutSpec xs m Q X → Func.wp Γ wc_layout_body xs m Q X := by
  rintro ⟨cx, ⟨⟩⟩ m Q X ⟨s, R, hCxEq, hCap, hNw, hMBd, hm, hQ⟩
  subst hCxEq
  simp only [wcCtxMem_eq_At] at hm
  sym =>
    fsteps_nogrp
    · ftactic => intro h; cases h
    · ftactic => intro _; rw [← wcCtxMem_eq_At] at hm; exact hm
    · ftactic =>
        intro _
        have hL : s.L.toNat < 2 ^ 32 := s.L.isLt
        have hNb : s.n_bad.toNat < 2 ^ 32 := s.n_bad.isLt
        have hC : s.C.toNat < 2 ^ 32 := s.C.isLt
        have hA : s.A.toNat < 2 ^ 32 := s.A.isLt
        have hMlt : s.M.toNat < 2 ^ 32 := s.M.isLt
        have hLnxtBv : ((4#64 * BitVec.setWidth 64 s.L + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
            BitVec.ofNat 64 (align8Nat (4 * s.L.toNat)) := by
          rw [show 4#64 * BitVec.setWidth 64 s.L = BitVec.ofNat 64 (4 * s.L.toNat) by
            apply BitVec.eq_of_toNat_eq; c0_bv_omega [hL]]
          exact bv64_align8_eq (by omega)
        have hLrstBv : ((BitVec.setWidth 64 s.L + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
            BitVec.ofNat 64 (align8Nat s.L.toNat) := by
          rw [show BitVec.setWidth 64 s.L = BitVec.ofNat 64 s.L.toNat by
            apply BitVec.eq_of_toNat_eq; c0_bv_omega [hL]]
          exact bv64_align8_eq (by omega)
        have hBadBv : ((4#64 * BitVec.setWidth 64 s.n_bad + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
            BitVec.ofNat 64 (align8Nat (4 * s.n_bad.toNat)) := by
          rw [show 4#64 * BitVec.setWidth 64 s.n_bad = BitVec.ofNat 64 (4 * s.n_bad.toNat) by
            apply BitVec.eq_of_toNat_eq; c0_bv_omega [hNb]]
          exact bv64_align8_eq (by omega)
        have hConsBv : ((4#64 * BitVec.setWidth 64 s.C + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
            BitVec.ofNat 64 (align8Nat (4 * s.C.toNat)) := by
          rw [show 4#64 * BitVec.setWidth 64 s.C = BitVec.ofNat 64 (4 * s.C.toNat) by
            apply BitVec.eq_of_toNat_eq; c0_bv_omega [hC]]
          exact bv64_align8_eq (by omega)
        have hAndsBv : 8#64 * BitVec.setWidth 64 s.A = BitVec.ofNat 64 (8 * s.A.toNat) := by
          apply BitVec.eq_of_toNat_eq; c0_bv_omega [hA]
        have hValBv : ((BitVec.setWidth 64 s.M + 8#64) &&& 0xFFFFFFFFFFFFFFF8#64) =
            BitVec.ofNat 64 (align8Nat (s.M.toNat + 1)) := by
          rw [show BitVec.setWidth 64 s.M + 8#64 = BitVec.ofNat 64 (s.M.toNat + 1) + 7#64 by
            apply BitVec.eq_of_toNat_eq; c0_bv_omega [hMlt]]
          exact bv64_align8_eq (by omega)
        have hNeedLe : wcNeedBytes s ≤ s.work_cap.toNat := by
          have hAl1 := align8Nat_le_add7 (4 * s.L.toNat)
          have hAl2 := align8Nat_le_add7 s.L.toNat
          have hAl3 := align8Nat_le_add7 (4 * s.n_bad.toNat)
          have hAl4 := align8Nat_le_add7 (4 * s.C.toNat)
          have hAl5 := align8Nat_le_add7 (s.M.toNat + 1)
          have hNgt := hc
          rw [show (4 * BitVec.setWidth 64 s.L + 7 &&& 18446744073709551608) =
              BitVec.ofNat 64 (align8Nat (4 * s.L.toNat)) from hLnxtBv,
            show (BitVec.setWidth 64 s.L + 7 &&& 18446744073709551608) =
              BitVec.ofNat 64 (align8Nat s.L.toNat) from hLrstBv,
            show (4 * BitVec.setWidth 64 s.n_bad + 7 &&& 18446744073709551608) =
              BitVec.ofNat 64 (align8Nat (4 * s.n_bad.toNat)) from hBadBv,
            show (4 * BitVec.setWidth 64 s.C + 7 &&& 18446744073709551608) =
              BitVec.ofNat 64 (align8Nat (4 * s.C.toNat)) from hConsBv,
            show (BitVec.setWidth 64 s.M + 8 &&& 18446744073709551608) =
              BitVec.ofNat 64 (align8Nat (s.M.toNat + 1)) from hValBv] at hNgt
          unfold wcNeedBytes wcCtxBytesNat
          simp only [BitVec.toNat_ofNat] at hNgt
          rw [show (168 : BitVec 64).toNat = 168 from rfl,
            show (8 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega : align8Nat (4 * s.L.toNat) < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : align8Nat s.L.toNat < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : align8Nat (4 * s.n_bad.toNat) < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : align8Nat (4 * s.C.toNat) < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : align8Nat (s.M.toNat + 1) < 2 ^ 64)] at hNgt
          omega
        let s' : WcCtxState := {
          s with
          lnxt := s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat
          lrst := s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat +
            BitVec.ofNat 64 (align8Nat (4 * s.L.toNat))
          bad := s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat +
            BitVec.ofNat 64 (align8Nat (4 * s.L.toNat)) +
            BitVec.ofNat 64 (align8Nat s.L.toNat)
          cons := s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat +
            BitVec.ofNat 64 (align8Nat (4 * s.L.toNat)) +
            BitVec.ofNat 64 (align8Nat s.L.toNat) +
            BitVec.ofNat 64 (align8Nat (4 * s.n_bad.toNat))
          ands := s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat +
            BitVec.ofNat 64 (align8Nat (4 * s.L.toNat)) +
            BitVec.ofNat 64 (align8Nat s.L.toNat) +
            BitVec.ofNat 64 (align8Nat (4 * s.n_bad.toNat)) +
            BitVec.ofNat 64 (align8Nat (4 * s.C.toNat))
          val := s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat +
            BitVec.ofNat 64 (align8Nat (4 * s.L.toNat)) +
            BitVec.ofNat 64 (align8Nat s.L.toNat) +
            BitVec.ofNat 64 (align8Nat (4 * s.n_bad.toNat)) +
            BitVec.ofNat 64 (align8Nat (4 * s.C.toNat)) +
            BitVec.ofNat 64 (8 * s.A.toNat)
          state := s.work_ptr + BitVec.ofNat 64 wcCtxBytesNat +
            BitVec.ofNat 64 (align8Nat (4 * s.L.toNat)) +
            BitVec.ofNat 64 (align8Nat s.L.toNat) +
            BitVec.ofNat 64 (align8Nat (4 * s.n_bad.toNat)) +
            BitVec.ofNat 64 (align8Nat (4 * s.C.toNat)) +
            BitVec.ofNat 64 (8 * s.A.toNat) +
            BitVec.ofNat 64 (align8Nat (s.M.toNat + 1))
        }
        have hPtrs : WcArenaPtrs s' :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hNeedLe⟩
        have hPres : WcLayoutPreserves s' s :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        refine wc_layout_ok_of_mem hPres hPtrs ?_
        rw [wcCtxMem_eq_At]
        have hEq : toWcCtx s' =
            (((((((toWcCtx s).set_lnxt (s.work_ptr + 168#64)).set_lrst
              (s.work_ptr + 168#64 + (4#64 * BitVec.setWidth 64 s.L + 7#64 &&&
                0xFFFFFFFFFFFFFFF8#64))).set_bad
              (s.work_ptr + 168#64 + (4#64 * BitVec.setWidth 64 s.L + 7#64 &&&
                0xFFFFFFFFFFFFFFF8#64) +
                (BitVec.setWidth 64 s.L + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64))).set_cons
              (s.work_ptr + 168#64 + (4#64 * BitVec.setWidth 64 s.L + 7#64 &&&
                0xFFFFFFFFFFFFFFF8#64) +
                (BitVec.setWidth 64 s.L + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64) +
                (4#64 * BitVec.setWidth 64 s.n_bad + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64))).set_ands
              (s.work_ptr + 168#64 + (4#64 * BitVec.setWidth 64 s.L + 7#64 &&&
                0xFFFFFFFFFFFFFFF8#64) +
                (BitVec.setWidth 64 s.L + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64) +
                (4#64 * BitVec.setWidth 64 s.n_bad + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64) +
                (4#64 * BitVec.setWidth 64 s.C + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64))).set_val
              (s.work_ptr + 168#64 + (4#64 * BitVec.setWidth 64 s.L + 7#64 &&&
                0xFFFFFFFFFFFFFFF8#64) +
                (BitVec.setWidth 64 s.L + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64) +
                (4#64 * BitVec.setWidth 64 s.n_bad + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64) +
                (4#64 * BitVec.setWidth 64 s.C + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64) +
                8#64 * BitVec.setWidth 64 s.A)).set_state
              (s.work_ptr + 168#64 + (4#64 * BitVec.setWidth 64 s.L + 7#64 &&&
                0xFFFFFFFFFFFFFFF8#64) +
                (BitVec.setWidth 64 s.L + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64) +
                (4#64 * BitVec.setWidth 64 s.n_bad + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64) +
                (4#64 * BitVec.setWidth 64 s.C + 7#64 &&& 0xFFFFFFFFFFFFFFF8#64) +
                8#64 * BitVec.setWidth 64 s.A +
                (BitVec.setWidth 64 s.M + 8#64 &&& 0xFFFFFFFFFFFFFFF8#64)) := by
          have h0 : toWcCtx s' =
              (((((((toWcCtx s).set_lnxt s'.lnxt).set_lrst s'.lrst).set_bad s'.bad).set_cons
                s'.cons).set_ands s'.ands).set_val s'.val).set_state s'.state := rfl
          rw [h0]
          dsimp only [s']
          rw [show BitVec.ofNat 64 wcCtxBytesNat = 168#64 from rfl,
            ← hLnxtBv, ← hLrstBv, ← hBadBv, ← hConsBv, ← hAndsBv, ← hValBv]
        rw [hEq]
        framecalc
    · ftactic => intro h; cases h

end LeanQbe.T.Examples.Cec.Witness.Proofs
