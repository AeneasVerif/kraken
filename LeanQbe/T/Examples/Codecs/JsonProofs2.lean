/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.Spec
public import LeanQbe.T.Examples.Codecs.JsonSpec
public import LeanQbe.T.Examples.Codecs.JsonProgram
public import LeanQbe.T.Examples.Codecs.JsonProofs1
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.WP
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Codecs.ProofKit
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.C0Grind
meta import LeanQbe.T.Logic.C0Grind

/-!
# Verified RFC 8259 Strict UTF-8 JSON Scanner Proofs — Part 2 (`Codecs.JsonProofs2`)

String, literal, and atom WP proofs (`json_scan_string`, `json_match_{true,false,null}`,
`json_scan_atom`) and state-machine invariant/step lemmas for `json_scan_core` (`<= std3`).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option framecalc.check true

namespace LeanQbe.T.Examples.Codecs

open Std Std.ExtHashMap LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes

public section

private theorem utf8ByteClass_lt12_fin (hi lo : Fin 16) :
    utf8ByteClass (UInt8.ofNat (16 * hi.val + lo.val)) < 12 := by decide +revert

private theorem utf8ByteClass_lt12 (b : UInt8) : utf8ByteClass b < 12 := by
  have hb := b.toNat_lt
  let hi : Fin 16 := ⟨b.toNat / 16, by omega⟩
  let lo : Fin 16 := ⟨b.toNat % 16, by omega⟩
  have h : b = UInt8.ofNat (16 * hi.val + lo.val) :=
    UInt8.toNat_inj.mp (by simp [hi, lo]; omega)
  rw [h]; exact utf8ByteClass_lt12_fin hi lo

private theorem utf8DfaStep_lt9_fin (s : Fin 9) (c : Fin 12) :
    utf8DfaStep s.val c.val < 9 := by decide +revert

private theorem utf8DfaStep_lt9 {s c : Nat} (hs : s < 9) (hc : c < 12) :
    utf8DfaStep s c < 9 :=
  utf8DfaStep_lt9_fin ⟨s, hs⟩ ⟨c, hc⟩

theorem jsonU8_eq_of_bv {bs src : List UInt8} {p : Nat} {k : UInt8}
    {hpB : p < bs.length} {hpS : p < src.length}
    (hbEq : bs[p]'hpB = src[p]'hpS)
    (hc : BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop p).take 1))) =
      BitVec.ofNat 64 k.toNat) : bs[p]'hpB = k := by
  rw [hbEq]; simpa using (u8_load_eq_iff src p hpS k.toNat k.toNat_lt).mp hc

theorem jsonU8_ne_of_bv {bs src : List UInt8} {p : Nat} {k : UInt8}
    {hpB : p < bs.length} {hpS : p < src.length}
    (hbEq : bs[p]'hpB = src[p]'hpS)
    (hc : BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop p).take 1))) ≠
      BitVec.ofNat 64 k.toNat) : bs[p]'hpB ≠ k :=
  fun h => hc ((u8_load_eq_iff src p hpS k.toNat k.toNat_lt).mpr (by simpa [hbEq] using h))

private theorem jsonScanString_open_ne {bs src : List UInt8} {len pos : BitVec 64}
    (hbs : bs = src.take len.toNat) (hlen : len.toNat ≤ src.length) (hlt : pos.toNat < len.toNat)
    (hc : BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop pos.toNat).take 1))) ≠ 34#64) :
    jsonScanStringAt bs pos.toNat = none := by
  have hbLt : pos.toNat < bs.length := by rw [hbs, List.length_take_of_le hlen]; exact hlt
  have hne : bs[pos.toNat]'hbLt ≠ 0x22 := fun h =>
    hc ((u8_load_eq_iff src pos.toNat (Nat.lt_of_lt_of_le hlt hlen) 34 (by decide)).mpr
      (u8_load_eq_of hbs hlen hlt ▸ h))
  unfold jsonScanStringAt; simp [hbLt, hne]

private theorem jsonScanString_open_eq {bs src : List UInt8} {len pos : BitVec 64}
    (hbs : bs = src.take len.toNat) (hlen : len.toNat ≤ src.length) (hlt : pos.toNat < len.toNat)
    (hc : BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop pos.toNat).take 1))) = 34#64) :
    jsonScanStringAt bs pos.toNat = jsonScanStrAtPos bs (pos.toNat + 1) 0 ∧
    (pos + 1#64).toNat = pos.toNat + 1 ∧ (pos + 1#64).toNat ≤ len.toNat := by
  have hbLt : pos.toNat < bs.length := by rw [hbs, List.length_take_of_le hlen]; exact hlt
  have h34 : bs[pos.toNat]'hbLt = 0x22 := by
    rw [u8_load_eq_of hbs hlen hlt]
    exact (u8_load_eq_iff src pos.toNat (Nat.lt_of_lt_of_le hlt hlen) 34 (by decide)).mp hc
  obtain ⟨h1, hle, _, _⟩ := ProofKit.bv64_step1_bv hlt
  exact ⟨by unfold jsonScanStringAt; simp [hbLt, h34], h1, hle⟩

private theorem jsonScanString_close_eq {bs src : List UInt8} {len pCur stCur : BitVec 64}
    {startPos : Nat}
    (hbs : bs = src.take len.toNat) (hlen : len.toNat ≤ src.length) (hpLt : pCur.toNat < len.toNat)
    (hst0 : stCur = 0#64)
    (hc : BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop pCur.toNat).take 1))) = 34#64)
    (hinv : jsonOptPosVal (jsonScanStrAtPos bs pCur.toNat stCur.toNat) =
      jsonOptPosVal (jsonScanStrAtPos bs startPos 0)) :
    jsonOptPosVal (jsonScanStrAtPos bs startPos 0) = pCur + 1#64 := by
  have hbCur : pCur.toNat < bs.length := by rw [hbs, List.length_take_of_le hlen]; exact hpLt
  have hb34 : bs[pCur.toNat]'hbCur = 0x22 := by
    rw [u8_load_eq_of hbs hlen hpLt]
    exact (u8_load_eq_iff src pCur.toNat (Nat.lt_of_lt_of_le hpLt hlen) 34 (by decide)).mp hc
  have hL : jsonScanStrAtPos bs pCur.toNat stCur.toNat =
      jsonScanStrLoop bs ((bs.length - (pCur.toNat + 1)) + 1) pCur.toNat 0 := by
    subst hst0; unfold jsonScanStrAtPos; congr 1; omega
  rw [hL, jsonScanStrLoop_succ] at hinv
  simp only [hbCur, ↓reduceDIte, beq_self_eq_true, ↓reduceIte, hb34, jsonOptPosVal] at hinv
  rw [← (ProofKit.bv64_step1_bv hpLt).2.2.2] at hinv
  exact hinv.symm

private theorem jsonScanString_ctrl_err {bs src : List UInt8} {len pCur stCur : BitVec 64}
    (hbs : bs = src.take len.toNat) (hlen : len.toNat ≤ src.length) (hpLt : pCur.toNat < len.toNat)
    (hst0 : stCur = 0#64)
    (hc : (BitVec.ofInt 8 (Int.ofBytes ((src.drop pCur.toNat).take 1))).toNat % 2 ^ 64 <
      32 % 2 ^ 64) :
    jsonScanStrAtPos bs pCur.toNat stCur.toNat = none := by
  have hbCur : pCur.toNat < bs.length := by rw [hbs, List.length_take_of_le hlen]; exact hpLt
  have hsCur := Nat.lt_of_lt_of_le hpLt hlen
  have hlt32 : (bs[pCur.toNat]'hbCur).toNat < 32 := by
    rw [u8_load_eq_of hbs hlen hpLt, ← u8_load_toNat_mod src pCur.toNat hsCur]; exact hc
  have hL : jsonScanStrAtPos bs pCur.toNat stCur.toNat =
      jsonScanStrLoop bs ((bs.length - (pCur.toNat + 1)) + 1) pCur.toNat 0 := by
    subst hst0; unfold jsonScanStrAtPos; congr 1; omega
  rw [hL, jsonScanStrLoop_succ]
  have hne34 : (bs[pCur.toNat]'hbCur == 0x22) = false :=
    beq_false_of_ne (fun h => by rw [h] at hlt32; revert hlt32; decide)
  have hne92 : (bs[pCur.toNat]'hbCur == 0x5c) = false :=
    beq_false_of_ne (fun h => by rw [h] at hlt32; revert hlt32; decide)
  have hbLt32 : bs[pCur.toNat]'hbCur < 0x20 := UInt8.lt_iff_toNat_lt.mpr hlt32
  simp [hbCur, hne34, hne92, hbLt32]

private theorem jsonScanString_esc_res {bs src : List UInt8} {len pCur : BitVec 64}
    {startPos : Nat}
    (hbs : bs = src.take len.toNat) (hlen : len.toNat ≤ src.length)
    (hltMax : len.toNat < 2 ^ 64 - 1) (hpLt : pCur.toNat < len.toNat)
    (hb92 : bs[pCur.toNat]'(by rw [hbs, List.length_take_of_le hlen]; exact hpLt) = 0x5c)
    (hinv : jsonOptPosVal (jsonScanStrAtPos bs pCur.toNat 0) =
      jsonOptPosVal (jsonScanStrAtPos bs startPos 0)) :
    (jsonOptPosVal (jsonScanStrEscape (src.take len.toNat) some pCur.toNat) =
        0xffffffffffffffff#64 →
      jsonOptPosVal (jsonScanStrAtPos bs startPos 0) = 0xffffffffffffffff#64) ∧
    (jsonOptPosVal (jsonScanStrEscape (src.take len.toNat) some pCur.toNat) ≠
        0xffffffffffffffff#64 →
      let npBv := jsonOptPosVal (jsonScanStrEscape (src.take len.toNat) some pCur.toNat)
      npBv.toNat ≤ len.toNat ∧ pCur.toNat < npBv.toNat ∧
      jsonOptPosVal (jsonScanStrAtPos bs npBv.toNat 0) =
        jsonOptPosVal (jsonScanStrAtPos bs startPos 0)) := by
  have hbCur : pCur.toNat < bs.length := by rw [hbs, List.length_take_of_le hlen]; exact hpLt
  have hne34 : bs[pCur.toNat]'hbCur ≠ 0x22 := by rw [hb92]; decide
  rw [jsonScanStr_esc_eq hbCur hb92 hne34] at hinv
  have hbsLen : bs.length = len.toNat := by rw [hbs, List.length_take_of_le hlen]
  refine ⟨fun herr => ?_, fun hok => ?_⟩
  · cases hx : jsonScanStrEscape (src.take len.toNat) some pCur.toNat with
    | none => rw [← hbs] at hx; rw [hx, jsonOptPosVal] at hinv; exact hinv.symm
    | some np =>
        have hbp := jsonScanStrEscape_bounds (hbs ▸ hx)
        rw [hx] at herr
        exact absurd herr (optPos_ne_err (by omega))
  · cases hx : jsonScanStrEscape (src.take len.toNat) some pCur.toNat with
    | none => rw [hx] at hok; exact absurd rfl hok
    | some np =>
        have hbp := jsonScanStrEscape_bounds (hbs ▸ hx)
        have hnpEq : (jsonOptPosVal (some np)).toNat = np := optPos_toNat (by omega)
        dsimp only; rw [hnpEq]
        rw [← hbs] at hx; rw [hx] at hinv; dsimp only at hinv
        exact ⟨hbsLen ▸ hbp.2, by omega, hinv⟩

private theorem jsonScanString_utf8_res {bs src : List UInt8} {len pCur stArg : BitVec 64}
    {startPos : Nat}
    (hbs : bs = src.take len.toNat) (hlen : len.toNat ≤ src.length)
    (hpLt : pCur.toNat < len.toNat) (hstArg : stArg.toNat < 9)
    (hstCond : stArg.toNat ≠ 0 ∨
      (stArg.toNat = 0 ∧
        bs[pCur.toNat]'(by rw [hbs, List.length_take_of_le hlen]; exact hpLt) ≠ 0x22 ∧
        bs[pCur.toNat]'(by rw [hbs, List.length_take_of_le hlen]; exact hpLt) ≠ 0x5c ∧
        ¬ bs[pCur.toNat]'(by rw [hbs, List.length_take_of_le hlen]; exact hpLt) < 0x20))
    (hinv : jsonOptPosVal (jsonScanStrAtPos bs pCur.toNat stArg.toNat) =
      jsonOptPosVal (jsonScanStrAtPos bs startPos 0)) :
    let rawB := UInt8.ofNat
      ((BitVec.ofInt 8 (Int.ofBytes ((src.drop pCur.toNat).take 1))).toNat % 2 ^ 64)
    let zextB := UInt8.ofNat
      (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes ((src.drop pCur.toNat).take 1)))).toNat
    (BitVec.ofNat 64 (utf8DfaStep stArg.toNat (utf8ByteClass rawB)) = 1#64 →
      jsonOptPosVal (jsonScanStrAtPos bs startPos 0) = 0xffffffffffffffff#64) ∧
    (BitVec.ofNat 64 (utf8DfaStep stArg.toNat (utf8ByteClass rawB)) ≠ 1#64 →
      (pCur + 1).toNat ≤ len.toNat ∧ pCur.toNat < (pCur + 1).toNat ∧
      (BitVec.ofNat 64 (utf8DfaStep stArg.toNat (utf8ByteClass zextB))).toNat < 9 ∧
      jsonOptPosVal (jsonScanStrAtPos bs (pCur + 1).toNat
        (BitVec.ofNat 64 (utf8DfaStep stArg.toNat (utf8ByteClass zextB))).toNat) =
        jsonOptPosVal (jsonScanStrAtPos bs startPos 0)) := by
  intro rawB zextB
  have hbCur : pCur.toNat < bs.length := by rw [hbs, List.length_take_of_le hlen]; exact hpLt
  have hsCur := Nat.lt_of_lt_of_le hpLt hlen
  have hbEq : bs[pCur.toNat]'hbCur = src[pCur.toNat]'hsCur := u8_load_eq_of hbs hlen hpLt
  have hrawEq : rawB = bs[pCur.toNat]'hbCur := by
    dsimp only [rawB]; rw [u8_of_ofInt_mod src pCur.toNat hsCur, hbEq]
  have hzextEq : zextB = bs[pCur.toNat]'hbCur := by
    dsimp only [zextB]; rw [u8_of_ofInt src pCur.toNat hsCur, hbEq]
  have hstep := jsonScanStr_step_utf8 hbCur hstCond
  dsimp only at hstep; rw [hstep] at hinv
  have hlt9 := utf8DfaStep_lt9 hstArg (utf8ByteClass_lt12 (bs[pCur.toNat]'hbCur))
  have hlt64 : utf8DfaStep stArg.toNat (utf8ByteClass (bs[pCur.toNat]'hbCur)) < 2 ^ 64 :=
    Nat.lt_trans hlt9 (by decide)
  have hp1 : (pCur + 1).toNat = pCur.toNat + 1 := (ProofKit.bv64_step1_bv hpLt).1
  refine ⟨fun h1 => ?_, fun hne1 => ?_⟩
  · rw [hrawEq] at h1
    have htn := congrArg BitVec.toNat h1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at htn
    simp only [show (utf8DfaStep stArg.toNat (utf8ByteClass (bs[pCur.toNat]'hbCur)) == 1) = true
      by simp [htn], ↓reduceIte, jsonOptPosVal] at hinv
    exact hinv.symm
  · rw [hrawEq] at hne1
    have hsne : (utf8DfaStep stArg.toNat (utf8ByteClass (bs[pCur.toNat]'hbCur)) == 1) = false :=
      beq_false_of_ne (fun heq => hne1 (by rw [heq]))
    simp only [hsne, Bool.false_eq_true, ↓reduceIte] at hinv
    have hstNat : (BitVec.ofNat 64
        (utf8DfaStep stArg.toNat (utf8ByteClass (bs[pCur.toNat]'hbCur)))).toNat =
        utf8DfaStep stArg.toNat (utf8ByteClass (bs[pCur.toNat]'hbCur)) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    rw [hzextEq, hstNat, hp1]
    exact ⟨hpLt, Nat.lt_succ_self _, hlt9, hinv⟩

theorem jsonScanString_wp (Γ : Env)
    (hUtf8 : Γ.Has "json_utf8_step" jsonUtf8StepSpec)
    (hEsc : Γ.Has "json_scan_escape" jsonScanEscapeSpec) :
    ∀ xs m Q X, jsonScanStringSpec xs m Q X → Func.wp Γ json_scan_string_body xs m Q X := by
  rintro ⟨bufPtr, len, pos, ⟨⟩⟩ mem Q X ⟨src, R, hlen, hltMax, hsFit, hm, hQ⟩
  obtain ⟨bs, hbs⟩ : ∃ bs : List UInt8, bs = src.take len.toNat := ⟨_, rfl⟩
  have hbsLen : bs.length = len.toNat := by rw [hbs, List.length_take_of_le hlen]
  rw [← hbs] at hQ
  unfold Func.wp json_scan_string_body
  sym =>
    fsteps_nogrp
    · tactic =>
        have hnone : jsonScanStringAt bs pos.toNat = none := by
          unfold jsonScanStringAt
          exact dite_eq_right (fun h => absurd (hbsLen ▸ h) (Nat.not_lt.mpr hc))
        simpa [hnone, jsonOptPosVal] using hQ
    · tactic =>
        have hlt := Nat.lt_of_not_le (by assumption : ¬ len.toNat ≤ pos.toNat)
        rwa [jsonScanString_open_ne hbs hlen hlt hc, jsonOptPosVal] at hQ
    · tactic =>
        have hlt := Nat.lt_of_not_le (by assumption : ¬ len.toNat ≤ pos.toNat)
        obtain ⟨hstr, h1, hp1Le⟩ := jsonScanString_open_eq hbs hlen hlt hc
        rw [hstr] at hQ
        refine wp_loop_inv (ts := [i64, i64])
          (fun (pCur, stCur, ()) m => m = mem ∧ pCur.toNat ≤ len.toNat ∧ stCur.toNat < 9 ∧
            jsonOptPosVal (jsonScanStrAtPos bs pCur.toNat stCur.toNat) =
              jsonOptPosVal (jsonScanStrAtPos bs (pos.toNat + 1) 0))
          (fun (pCur, _, ()) _ => len.toNat - pCur.toNat)
          (fun _ _ => ?_) (fun _ ⟨pCur, stCur, ⟨⟩⟩ m ⟨rfl, hpLe, hstLt, hinv⟩ hRec => ?_)
        · sym => fsteps; tactic => exact ⟨rfl, hp1Le, by decide, by rw [h1]; rfl⟩
        · by_cases hpLt : pCur.toNat < len.toNat
          · have hbCur : pCur.toNat < bs.length := hbsLen.symm ▸ hpLt
            have hsCur : pCur.toNat < src.length := Nat.lt_of_lt_of_le hpLt hlen
            have hbEq : bs[pCur.toNat]'hbCur = src[pCur.toNat]'hsCur := u8_load_eq_of hbs hlen hpLt
            sym =>
              fsteps_nogrp
              ftactic =>
                clear hc
                refine wp_join_group
                  (fun (pN, stN, ()) ml => ml = m ∧ pN.toNat ≤ len.toNat ∧
                    pCur.toNat < pN.toNat ∧ stN.toNat < 9 ∧
                    jsonOptPosVal (jsonScanStrAtPos bs pN.toNat stN.toNat) =
                      jsonOptPosVal (jsonScanStrAtPos bs (pos.toNat + 1) 0))
                  (fun _ ⟨pN, stN, ⟨⟩⟩ ml ⟨hml, hpN, hgtN, hstN, hinvN⟩ => by
                    sym => fstep; tactic =>
                      exact hRec _ ml (Nat.sub_lt_sub_left hpLt hgtN) ⟨hml, hpN, hstN, hinvN⟩)
                  (fun _ hJs => by
                    sym =>
                      fsteps_nogrp
                      · tactic =>
                          rwa [jsonScanString_close_eq hbs hlen hpLt (by assumption) hc hinv] at hQ
                      · tactic =>
                          have hst0Bv : stCur = 0#64 := by assumption
                          have hne34 := jsonU8_ne_of_bv (k := 0x22) hbEq hc
                          clear hc
                          refine wp_join_group
                            (fun (pN, stN, ()) ml => ml = m ∧ pN.toNat ≤ len.toNat ∧
                              pCur.toNat < pN.toNat ∧ stN.toNat < 9 ∧
                              jsonOptPosVal (jsonScanStrAtPos bs pN.toNat stN.toNat) =
                                jsonOptPosVal (jsonScanStrAtPos bs (pos.toNat + 1) 0))
                            (fun _ ⟨pN, stN, ⟨⟩⟩ ml h => by
                              sym => fstep; tactic => exact hJs (pN, stN, ()) ml h)
                            (fun _ _ => by
                              sym =>
                                fsteps_nogrp
                                · tactic =>
                                    have hb92 := jsonU8_eq_of_bv (k := 0x5c) hbEq hc
                                    have hst0 : stCur.toNat = 0 := by rw [hst0Bv]; rfl
                                    rw [hst0] at hinv
                                    have hesc :=
                                      jsonScanString_esc_res hbs hlen hltMax hpLt hb92 hinv
                                    clear hc
                                    sym =>
                                      fcall hEsc
                                      fsteps_nogrp
                                      · tactic => rwa [hesc.1 hc] at hQ
                                      · tactic =>
                                          obtain ⟨hnpLe, hnpGt, hinvN⟩ := hesc.2 hc
                                          exact ⟨rfl, hnpLe, hnpGt, hstLt, hst0 ▸ hinvN⟩
                                · tactic =>
                                    rwa [← hinv, jsonScanString_ctrl_err hbs hlen hpLt hst0Bv hc,
                                      jsonOptPosVal] at hQ
                                · tactic =>
                                    have hne92 := jsonU8_ne_of_bv (k := 0x5c) hbEq (by assumption)
                                    have hn32 : ¬ bs[pCur.toNat]'hbCur < 0x20 := fun h => hc (by
                                      rw [u8_load_toNat_mod src pCur.toNat hsCur, ← hbEq]
                                      exact UInt8.lt_iff_toNat_lt.mp h)
                                    have hst0 : stCur.toNat = 0 := by rw [hst0Bv]; rfl
                                    have hutf := jsonScanString_utf8_res (stArg := 0#64) hbs hlen
                                      hpLt (by decide) (Or.inr ⟨rfl, hne34, hne92, hn32⟩)
                                      (hst0 ▸ hinv)
                                    clear hc
                                    sym =>
                                      fcall hUtf8
                                      · fsteps_nogrp
                                        · tactic => rwa [hutf.1 hc] at hQ
                                        · tactic =>
                                            obtain ⟨hp1Le', hp1Gt, hlt9, hinvN⟩ := hutf.2 hc
                                            exact ⟨rfl, hp1Le', hp1Gt, hlt9, hinvN⟩
                                      all_goals try tactic => exact bv64_load_setWidth_lt _
                                all_goals try tactic => exact bv64_load_setWidth_lt _)
                      · tactic =>
                          have hstnz : stCur.toNat ≠ 0 := fun h =>
                            hc (BitVec.eq_of_toNat_eq (by simpa using h))
                          have hutf :=
                            jsonScanString_utf8_res hbs hlen hpLt hstLt (Or.inl hstnz) hinv
                          clear hc
                          sym =>
                            fcall hUtf8
                            · fsteps_nogrp
                              · tactic => rwa [hutf.1 hc] at hQ
                              · tactic =>
                                  obtain ⟨hp1Le', hp1Gt, hlt9, hinvN⟩ := hutf.2 hc
                                  exact ⟨rfl, hp1Le', hp1Gt, hlt9, hinvN⟩
                            all_goals try tactic => exact bv64_load_setWidth_lt _
                      all_goals try tactic => exact bv64_load_setWidth_lt _)
              all_goals try tactic => exact bv64_load_setWidth_lt _
          · sym =>
              fsteps_nogrp
              tactic =>
                have hpEq : pCur.toNat = bs.length :=
                  hbsLen ▸ ProofKit.nat_eq_of_le_not_lt hpLe hpLt
                rw [hpEq, jsonScanStr_step0_eof, jsonOptPosVal] at hinv
                rwa [← hinv] at hQ

private theorem jsonSliceRange_take4 {bs : List UInt8} {p : Nat} (hp : p + 4 ≤ bs.length) :
    jsonSliceRange bs p (p + 4) =
      [bs[p]'(by omega), bs[p + 1]'(by omega), bs[p + 2]'(by omega), bs[p + 3]'(by omega)] := by
  unfold jsonSliceRange
  rw [Nat.add_sub_cancel_left, List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
    List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
    List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
    List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]

private theorem jsonSliceRange_take5 {bs : List UInt8} {p : Nat} (hp : p + 5 ≤ bs.length) :
    jsonSliceRange bs p (p + 5) =
      [bs[p]'(by omega), bs[p + 1]'(by omega), bs[p + 2]'(by omega),
       bs[p + 3]'(by omega), bs[p + 4]'(by omega)] := by
  unfold jsonSliceRange
  rw [Nat.add_sub_cancel_left, List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
    List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
    List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
    List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
    List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]

private theorem jsonMatchLit_len_le {bs lit : List UInt8} {p : Nat}
    (h : jsonMatchLit bs lit p = true) : p + lit.length ≤ bs.length := by
  unfold jsonMatchLit at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

private theorem jsonMatchLit4_false_len {bs : List UInt8} {a0 a1 a2 a3 : UInt8} {p : Nat}
    (h : ¬ p + 4 ≤ bs.length) : jsonMatchLit bs [a0, a1, a2, a3] p = false := by
  simp [jsonMatchLit, h]

private theorem jsonMatchLit5_false_len {bs : List UInt8} {a0 a1 a2 a3 a4 : UInt8} {p : Nat}
    (h : ¬ p + 5 ≤ bs.length) : jsonMatchLit bs [a0, a1, a2, a3, a4] p = false := by
  simp [jsonMatchLit, h]

private theorem jsonMatchLit4_eq {bs : List UInt8} {a0 a1 a2 a3 : UInt8} {p : Nat}
    (hp : p + 4 ≤ bs.length) :
    jsonMatchLit bs [a0, a1, a2, a3] p =
      (bs[p] == a0 && bs[p + 1] == a1 && bs[p + 2] == a2 && bs[p + 3] == a3) := by
  simp only [jsonMatchLit, List.length_cons, List.length_nil, hp, decide_true, Bool.true_and]
  rw [jsonSliceRange_take4 hp]; apply Bool.eq_iff_iff.mpr; simp [Bool.and_assoc]

private theorem jsonMatchLit5_eq {bs : List UInt8} {a0 a1 a2 a3 a4 : UInt8} {p : Nat}
    (hp : p + 5 ≤ bs.length) :
    jsonMatchLit bs [a0, a1, a2, a3, a4] p =
      (bs[p] == a0 && bs[p + 1] == a1 && bs[p + 2] == a2 && bs[p + 3] == a3 &&
        bs[p + 4] == a4) := by
  simp only [jsonMatchLit, List.length_cons, List.length_nil, hp, decide_true, Bool.true_and]
  rw [jsonSliceRange_take5 hp]; apply Bool.eq_iff_iff.mpr; simp [Bool.and_assoc]

private theorem jsonMatch_lt_of_lt {src : List UInt8} {len pos : BitVec 64} {k : Nat}
    (hlen : len.toNat ≤ src.length) (hposLe : pos.toNat ≤ len.toNat) (hk64 : k < 2 ^ 64)
    (hc : (2 ^ 64 - pos.toNat + len.toNat) % 2 ^ 64 < k % 2 ^ 64) :
    ¬ pos.toNat + k ≤ (src.take len.toNat).length := by
  rw [ProofKit.raw_sub64_eq hposLe len.isLt, Nat.mod_eq_of_lt hk64] at hc
  rw [List.length_take_of_le hlen]; omega

private theorem jsonMatch_ge_bnds {src : List UInt8} {len pos : BitVec 64} {n : Nat}
    (hlen : len.toNat ≤ src.length) (hposLe : pos.toNat ≤ len.toNat) (hn64 : n < 2 ^ 64)
    (hc : ¬ (2 ^ 64 - pos.toNat + len.toNat) % 2 ^ 64 < n % 2 ^ 64) :
    pos.toNat + n ≤ (src.take len.toNat).length ∧
    (0 < n → pos.toNat + 1 ≤ src.length) ∧
    ∀ k < n, (pos + BitVec.ofNat 64 k).toNat + 1 ≤ src.length := by
  rw [ProofKit.raw_sub64_eq hposLe len.isLt, Nat.mod_eq_of_lt hn64] at hc
  have hge : pos.toNat + n ≤ len.toNat := by omega
  refine ⟨by rw [List.length_take_of_le hlen]; exact hge, fun h0 => by omega, fun k hk => ?_⟩
  rw [(ProofKit.bv64_add_const_of_le (k := k) (by omega) len.isLt).1]; omega

private theorem jsonMatch_k_iff {src : List UInt8} {len pos : BitVec 64} {n : Nat}
    (k : Nat) (v : UInt8) (hlen : len.toNat ≤ src.length)
    (hge : pos.toNat + n ≤ (src.take len.toNat).length) (hkn : k < n) :
    have hk : pos.toNat + k < len.toNat := by
      rw [List.length_take_of_le hlen] at hge
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkn _) hge
    (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
        ((src.drop (pos + BitVec.ofNat 64 k).toNat).take 1))) = BitVec.ofNat 64 v.toNat →
      ((src.take len.toNat)[pos.toNat + k]'(by rw [List.length_take_of_le hlen]; exact hk) == v) =
        true) ∧
    (BitVec.setWidth 64 (BitVec.ofInt 8 (Int.ofBytes
        ((src.drop (pos + BitVec.ofNat 64 k).toNat).take 1))) ≠ BitVec.ofNat 64 v.toNat →
      ((src.take len.toNat)[pos.toNat + k]'(by rw [List.length_take_of_le hlen]; exact hk) == v) =
        false) := by
  have hk : pos.toNat + k < len.toNat := by
    rw [List.length_take_of_le hlen] at hge
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkn _) hge
  exact ProofKit.u8_slice_beq_of_load hlen hk
    (ProofKit.bv64_add_const_of_le (Nat.le_of_lt hk) len.isLt).1 v

theorem jsonMatchTrue_wp (Γ : Env) :
    ∀ xs m Q X, jsonMatchTrueSpec xs m Q X → Func.wp Γ json_match_true_body xs m Q X := by
  rintro ⟨bufPtr, len, pos, ⟨⟩⟩ mem Q X ⟨src, R, hlen, _hltMax, hsFit, hposLe, hm, hQ⟩
  unfold Func.wp json_match_true_body
  sym =>
    fstep; fstep; fstep; fstep
    · fsteps_nogrp; tactic =>
        simpa [jsonMatchLit4_false_len
          (jsonMatch_lt_of_lt hlen hposLe (by decide : 4 < 2 ^ 64) hc)] using hQ
    · tactic =>
        obtain ⟨hge, hb0', hbK⟩ := jsonMatch_ge_bnds hlen hposLe (by decide : 4 < 2 ^ 64) hc
        have hb0 := hb0' (by decide); have hb1 := hbK 1 (by decide)
        have hb2 := hbK 2 (by decide); have hb3 := hbK 3 (by decide)
        rw [jsonMatchLit4_eq hge] at hQ
        sym =>
          fsteps_nogrp
          · tactic =>
              have hf := (jsonMatch_k_iff 0 116 hlen hge (by decide)).2 hc
              simp only [Nat.add_zero] at hf; rw [hf] at hQ; simpa using hQ
          · tactic => rw [(jsonMatch_k_iff 1 114 hlen hge (by decide)).2 hc] at hQ; simpa using hQ
          · tactic => rw [(jsonMatch_k_iff 2 117 hlen hge (by decide)).2 hc] at hQ; simpa using hQ
          · tactic => rw [(jsonMatch_k_iff 3 101 hlen hge (by decide)).2 hc] at hQ; simpa using hQ
          · tactic =>
              have he0 := (jsonMatch_k_iff 0 116 hlen hge (by decide)).1 (by assumption)
              simp only [Nat.add_zero] at he0
              rw [he0, (jsonMatch_k_iff 1 114 hlen hge (by decide)).1 (by assumption),
                (jsonMatch_k_iff 2 117 hlen hge (by decide)).1 (by assumption),
                (jsonMatch_k_iff 3 101 hlen hge (by decide)).1 hc] at hQ
              simpa using hQ

theorem jsonMatchFalse_wp (Γ : Env) :
    ∀ xs m Q X, jsonMatchFalseSpec xs m Q X → Func.wp Γ json_match_false_body xs m Q X := by
  rintro ⟨bufPtr, len, pos, ⟨⟩⟩ mem Q X ⟨src, R, hlen, _hltMax, hsFit, hposLe, hm, hQ⟩
  unfold Func.wp json_match_false_body
  sym =>
    fstep; fstep; fstep; fstep
    · fsteps_nogrp; tactic =>
        simpa [jsonMatchLit5_false_len
          (jsonMatch_lt_of_lt hlen hposLe (by decide : 5 < 2 ^ 64) hc)] using hQ
    · tactic =>
        obtain ⟨hge, hb0', hbK⟩ := jsonMatch_ge_bnds hlen hposLe (by decide : 5 < 2 ^ 64) hc
        have hb0 := hb0' (by decide); have hb1 := hbK 1 (by decide); have hb2 := hbK 2 (by decide)
        have hb3 := hbK 3 (by decide); have hb4 := hbK 4 (by decide)
        rw [jsonMatchLit5_eq hge] at hQ
        sym =>
          fsteps_nogrp
          · tactic =>
              have hf := (jsonMatch_k_iff 0 102 hlen hge (by decide)).2 hc
              simp only [Nat.add_zero] at hf; rw [hf] at hQ; simpa using hQ
          · tactic => rw [(jsonMatch_k_iff 1 97 hlen hge (by decide)).2 hc] at hQ; simpa using hQ
          · tactic => rw [(jsonMatch_k_iff 2 108 hlen hge (by decide)).2 hc] at hQ; simpa using hQ
          · tactic => rw [(jsonMatch_k_iff 3 115 hlen hge (by decide)).2 hc] at hQ; simpa using hQ
          · tactic => rw [(jsonMatch_k_iff 4 101 hlen hge (by decide)).2 hc] at hQ; simpa using hQ
          · tactic =>
              have he0 := (jsonMatch_k_iff 0 102 hlen hge (by decide)).1 (by assumption)
              simp only [Nat.add_zero] at he0
              rw [he0, (jsonMatch_k_iff 1 97 hlen hge (by decide)).1 (by assumption),
                (jsonMatch_k_iff 2 108 hlen hge (by decide)).1 (by assumption),
                (jsonMatch_k_iff 3 115 hlen hge (by decide)).1 (by assumption),
                (jsonMatch_k_iff 4 101 hlen hge (by decide)).1 hc] at hQ
              simpa using hQ

theorem jsonMatchNull_wp (Γ : Env) :
    ∀ xs m Q X, jsonMatchNullSpec xs m Q X → Func.wp Γ json_match_null_body xs m Q X := by
  rintro ⟨bufPtr, len, pos, ⟨⟩⟩ mem Q X ⟨src, R, hlen, _hltMax, hsFit, hposLe, hm, hQ⟩
  unfold Func.wp json_match_null_body
  sym =>
    fstep; fstep; fstep; fstep
    · fsteps_nogrp; tactic =>
        simpa [jsonMatchLit4_false_len
          (jsonMatch_lt_of_lt hlen hposLe (by decide : 4 < 2 ^ 64) hc)] using hQ
    · tactic =>
        obtain ⟨hge, hb0', hbK⟩ := jsonMatch_ge_bnds hlen hposLe (by decide : 4 < 2 ^ 64) hc
        have hb0 := hb0' (by decide); have hb1 := hbK 1 (by decide)
        have hb2 := hbK 2 (by decide); have hb3 := hbK 3 (by decide)
        rw [jsonMatchLit4_eq hge] at hQ
        sym =>
          fsteps_nogrp
          · tactic =>
              have hf := (jsonMatch_k_iff 0 110 hlen hge (by decide)).2 hc
              simp only [Nat.add_zero] at hf; rw [hf] at hQ; simpa using hQ
          · tactic => rw [(jsonMatch_k_iff 1 117 hlen hge (by decide)).2 hc] at hQ; simpa using hQ
          · tactic => rw [(jsonMatch_k_iff 2 108 hlen hge (by decide)).2 hc] at hQ; simpa using hQ
          · tactic => rw [(jsonMatch_k_iff 3 108 hlen hge (by decide)).2 hc] at hQ; simpa using hQ
          · tactic =>
              have he0 := (jsonMatch_k_iff 0 110 hlen hge (by decide)).1 (by assumption)
              simp only [Nat.add_zero] at he0
              rw [he0, (jsonMatch_k_iff 1 117 hlen hge (by decide)).1 (by assumption),
                (jsonMatch_k_iff 2 108 hlen hge (by decide)).1 (by assumption),
                (jsonMatch_k_iff 3 108 hlen hge (by decide)).1 hc] at hQ
              simpa using hQ

private theorem jsonScanAtom_lit_val {src : List UInt8} {len p : BitVec 64}
    (lit : List UInt8) (hlen : len.toNat ≤ src.length) :
    jsonOptPosVal (if jsonMatchLit (src.take len.toNat) lit p.toNat
      then some (p.toNat + lit.length) else none) =
    if jsonMatchLit (src.take len.toNat) lit p.toNat
      then p + BitVec.ofNat 64 lit.length else 0xffffffffffffffff#64 := by
  cases hmL : jsonMatchLit (src.take len.toNat) lit p.toNat with
  | false => rfl
  | true =>
      have hle : p.toNat + lit.length ≤ len.toNat :=
        List.length_take_of_le hlen ▸ jsonMatchLit_len_le hmL
      simp [jsonOptPosVal, (ProofKit.bv64_add_const_of_le hle len.isLt).2]

theorem jsonScanAtom_wp (Γ : Env)
    (hStr : Γ.Has "json_scan_string" jsonScanStringSpec)
    (hTrue : Γ.Has "json_match_true" jsonMatchTrueSpec)
    (hFalse : Γ.Has "json_match_false" jsonMatchFalseSpec)
    (hNull : Γ.Has "json_match_null" jsonMatchNullSpec)
    (hNum : Γ.Has "json_scan_number" jsonScanNumberSpec)
    (hDigit : Γ.Has "json_is_digit" jsonIsDigitSpec) :
    ∀ xs m Q X, jsonScanAtomSpec xs m Q X → Func.wp Γ json_scan_atom_body xs m Q X := by
  rintro ⟨bufPtr, len, p, ⟨⟩⟩ mem Q X ⟨src, R, hlen, hltMax, hsFit, hpLt, hm, hQ⟩
  obtain ⟨bs, hbs⟩ : ∃ bs : List UInt8, bs = src.take len.toNat := ⟨_, rfl⟩
  have hbCur : p.toNat < bs.length := by rw [hbs, List.length_take_of_le hlen]; exact hpLt
  have hsCur : p.toNat < src.length := Nat.lt_of_lt_of_le hpLt hlen
  have hbEq : bs[p.toNat]'hbCur = src[p.toNat]'hsCur := u8_load_eq_of hbs hlen hpLt
  rw [← hbs] at hQ
  unfold jsonScanAtomPos at hQ
  simp only [hbCur, ↓reduceDIte] at hQ
  unfold Func.wp json_scan_atom_body
  sym =>
    fsteps_nogrp
    · tactic =>
        simp [jsonU8_eq_of_bv (k := 0x22) hbEq hc] at hQ
        sym => fcall hStr; fsteps_nogrp; tactic => simpa [hbs] using hQ
    · tactic =>
        simp [jsonU8_eq_of_bv (k := 0x74) hbEq hc] at hQ
        sym =>
          fcall hTrue; fsteps_nogrp; tactic =>
            have h := jsonScanAtom_lit_val [0x74, 0x72, 0x75, 0x65] (p := p) hlen
            dsimp only [List.length_cons, List.length_nil] at h
            rw [hbs, h] at hQ; exact hQ
    · tactic =>
        simp [jsonU8_eq_of_bv (k := 0x66) hbEq hc] at hQ
        sym =>
          fcall hFalse; fsteps_nogrp; tactic =>
            have h := jsonScanAtom_lit_val [0x66, 0x61, 0x6c, 0x73, 0x65] (p := p) hlen
            dsimp only [List.length_cons, List.length_nil] at h
            rw [hbs, h] at hQ; exact hQ
    · tactic =>
        simp [jsonU8_eq_of_bv (k := 0x6e) hbEq hc] at hQ
        sym =>
          fcall hNull; fsteps_nogrp; tactic =>
            have h := jsonScanAtom_lit_val [0x6e, 0x75, 0x6c, 0x6c] (p := p) hlen
            dsimp only [List.length_cons, List.length_nil] at h
            rw [hbs, h] at hQ; exact hQ
    · tactic =>
        simp [jsonU8_eq_of_bv (k := 0x2d) hbEq hc] at hQ
        sym => fcall hNum; fsteps_nogrp; tactic => simpa [hbs] using hQ
    · tactic =>
        simp only [beq_false_of_ne (jsonU8_ne_of_bv (k := 0x22) hbEq (by assumption)),
          beq_false_of_ne (jsonU8_ne_of_bv (k := 0x74) hbEq (by assumption)),
          beq_false_of_ne (jsonU8_ne_of_bv (k := 0x66) hbEq (by assumption)),
          beq_false_of_ne (jsonU8_ne_of_bv (k := 0x6e) hbEq (by assumption)),
          beq_false_of_ne (jsonU8_ne_of_bv (k := 0x2d) hbEq hc),
          Bool.false_eq_true, ↓reduceIte, Bool.false_or] at hQ
        sym =>
          fcall hDigit
          · fsteps_nogrp
            · tactic =>
                dsimp +zetaDelta only at hc
                simp only [u8_of_ofInt_mod src p.toNat hsCur, ← hbEq] at hc
                simp only [eq_true_of_ite_bv hc, ↓reduceIte] at hQ
                sym => fcall hNum; fsteps_nogrp; tactic => simpa [hbs] using hQ
            · tactic =>
                dsimp +zetaDelta only at hc
                simp only [u8_of_ofInt_mod src p.toNat hsCur, ← hbEq] at hc
                simpa [eq_false_of_ite_bv hc, jsonOptPosVal] using hQ
          all_goals try tactic => exact bv64_load_setWidth_lt _

theorem jsonMode_vals :
    jsonModeVal = 0 ∧ jsonModeAfter = 1 ∧ jsonModeObjKey = 2 ∧
    jsonFrmArr = 0 ∧ jsonFrmObj = 1 ∧
    jsonKindNull = 1 ∧ jsonKindBool = 2 ∧ jsonKindNum = 3 ∧
    jsonKindStr = 4 ∧ jsonKindArr = 5 ∧ jsonKindObj = 6 := by decide

theorem jsonFinishVal_bounds (st : JsonScanSt) (nextPos kind : Nat)
    (emptyCont : Bool) (hstk : st.stk.length ≤ st.pos) (hvc : st.valCount ≤ st.pos)
    (hmd : st.maxDepth ≤ st.pos) (hrk0 : st.rootKind ≤ 6)
    (hpos : st.pos < nextPos) (hk : kind ≤ 6)
    (hpos2 : emptyCont = false ∨ st.pos + 2 ≤ nextPos) :
    let st' := jsonFinishVal st nextPos kind emptyCont
    st'.valCount ≤ nextPos ∧ st'.maxDepth ≤ nextPos ∧ st'.rootKind ≤ 6 := by
  unfold jsonFinishVal jsonRecordVal; dsimp only
  have hrk : (if (st.rootKind == 0) = true then kind else st.rootKind) ≤ 6 := by
    by_cases h0 : st.rootKind = 0 <;> simp [h0, hk, hrk0]
  have hmd' : (if emptyCont && st.stk.length + 1 > st.maxDepth then st.stk.length + 1
      else st.maxDepth) ≤ nextPos := by
    split
    · rcases hpos2 with rfl | h2
      · simp at *
      · omega
    · omega
  exact ⟨by omega, hmd', hrk⟩

theorem jsonFinishVal_core_inv {maxCap : Nat} {bs : List UInt8} {st : JsonScanSt}
    {nextPos kind : Nat} {emptyCont : Bool}
    (hinv : JsonCoreInv maxCap bs st) (hk : kind ≤ 6)
    (hpos : st.pos < nextPos) (hnextLe : nextPos ≤ bs.length)
    (hpos2 : emptyCont = false ∨ st.pos + 2 ≤ nextPos) :
    let st' := jsonFinishVal st nextPos kind emptyCont
    st'.done = false ∧ st.pos < st'.pos ∧ JsonCoreInv maxCap bs st' := by
  have ⟨hd, _, _, hcap, hstk, hvc, hmd, hrk, hfs⟩ := hinv
  have hb := jsonFinishVal_bounds st nextPos kind emptyCont hstk hvc hmd hrk hpos hk hpos2
  exact ⟨hd, hpos, hd, hnextLe, Or.inr (Or.inl rfl), hcap,
    by unfold jsonFinishVal; exact Nat.le_trans hstk (Nat.le_of_lt hpos),
    hb.1, hb.2.1, hb.2.2, hfs⟩

theorem jsonCoreInv_step {maxCap : Nat} {bs : List UInt8} {st : JsonScanSt}
    {pos' mode' : Nat} {stk' : List UInt8} {vc' md' rk' : Nat}
    (hdone : st.done = false) (hposLe : pos' ≤ bs.length)
    (hm : mode' = jsonModeVal ∨ mode' = jsonModeAfter ∨ mode' = jsonModeObjKey)
    (hcap : stk'.length ≤ maxCap) (hstk : stk'.length ≤ pos')
    (hvc : vc' ≤ pos') (hmd : md' ≤ pos') (hrk : rk' ≤ 6)
    (hfs : ∀ f ∈ stk', f = jsonFrmArr ∨ f = jsonFrmObj) :
    JsonCoreInv maxCap bs ⟨pos', mode', stk', vc', md', rk', st.done⟩ :=
  ⟨hdone, hposLe, hm, hcap, hstk, hvc, hmd, hrk, hfs⟩

theorem jsonPushFrame_core_inv {maxCap : Nat} {bs : List UInt8} {st st' : JsonScanSt}
    {frm : UInt8} {nextPos nextMode kind : Nat}
    (hinv : JsonCoreInv maxCap bs st) (hfrm : frm = jsonFrmArr ∨ frm = jsonFrmObj)
    (hmode : nextMode = jsonModeVal ∨ nextMode = jsonModeObjKey) (hk : kind ≤ 6)
    (hpos : st.pos < nextPos) (hnextLe : nextPos ≤ bs.length)
    (h : jsonPushFrame maxCap st frm nextPos nextMode kind = some st') :
    st'.done = false ∧ st.pos < st'.pos ∧ JsonCoreInv maxCap bs st' := by
  unfold jsonPushFrame at h
  split at h
  · cases h
    have ⟨hd, _, _, hcap, hstk, hvc, hmd, hrk, hfs⟩ := hinv
    have hstk' : (frm :: st.stk).length ≤ nextPos := by simp; omega
    have hmd' : (if (frm :: st.stk).length > st.maxDepth then (frm :: st.stk).length
        else st.maxDepth) ≤ nextPos := by split <;> omega
    have hrk' : (if (st.rootKind == 0) = true then kind else st.rootKind) ≤ 6 := by
      split <;> omega
    refine ⟨hd, hpos, jsonCoreInv_step hd hnextLe
      (by rcases hmode with rfl | rfl <;> simp) (by simp; omega) hstk' (by omega) hmd' hrk' ?_⟩
    intro f hf; rcases List.mem_cons.mp hf with rfl | hm
    · exact hfrm
    · exact hfs f hm
  · cases h

theorem jsonStep_core_inv {maxCap : Nat} {bs : List UInt8} {st st' : JsonScanSt}
    (hinv : JsonCoreInv maxCap bs st) (hs : jsonStep maxCap bs st = some st') :
    (st'.done = true ∧ st'.valCount = st.valCount ∧ st'.maxDepth = st.maxDepth ∧
      st'.rootKind = st.rootKind) ∨
    (st'.done = false ∧ st.pos < st'.pos ∧ JsonCoreInv maxCap bs st') := by
  have ⟨hd, hposLe, hm, hcap, hstk, hvc, hmd, hrk, hfs⟩ := hinv
  have hgeP := jsonSkipWsAt_ge bs st.pos; have hleP := jsonSkipWsAt_le bs st.pos hposLe
  unfold jsonStep at hs; dsimp only at hs
  split at hs
  · split at hs
    · next hpLt =>
      split at hs
      · have hp2ge := jsonSkipWsAt_ge bs (jsonSkipWsAt bs st.pos + 1)
        have hp2le := jsonSkipWsAt_le bs (jsonSkipWsAt bs st.pos + 1) (by omega)
        split at hs
        · split at hs
          · cases hs
            exact Or.inr (jsonFinishVal_core_inv hinv (by decide) (by omega) (by omega)
              (Or.inr (by omega)))
          · exact Or.inr (jsonPushFrame_core_inv hinv (Or.inr rfl) (Or.inr rfl) (by decide)
              (by omega) (by omega) hs)
        · cases hs
      · split at hs
        · have hp2ge := jsonSkipWsAt_ge bs (jsonSkipWsAt bs st.pos + 1)
          have hp2le := jsonSkipWsAt_le bs (jsonSkipWsAt bs st.pos + 1) (by omega)
          split at hs
          · split at hs
            · cases hs
              exact Or.inr (jsonFinishVal_core_inv hinv (by decide) (by omega) (by omega)
                (Or.inr (by omega)))
            · exact Or.inr (jsonPushFrame_core_inv hinv (Or.inl rfl) (Or.inl rfl) (by decide)
                (by omega) (by omega) hs)
          · cases hs
        · split at hs
          · cases hx : jsonScanStringAt bs (jsonSkipWsAt bs st.pos) with
            | none => simp [hx] at hs
            | some p2 =>
                simp [hx] at hs; cases hs; have ⟨hgt, hle2⟩ := jsonScanStringAt_gt hx
                exact Or.inr (jsonFinishVal_core_inv hinv (by decide) (by omega) hle2 (Or.inl rfl))
          · split at hs
            · split at hs
              · next hlit => cases hs; exact Or.inr (jsonFinishVal_core_inv hinv (by decide)
                  (by omega) (jsonMatchLit_len_le hlit) (Or.inl rfl))
              · cases hs
            · split at hs
              · split at hs
                · next hlit => cases hs; exact Or.inr (jsonFinishVal_core_inv hinv (by decide)
                    (by omega) (jsonMatchLit_len_le hlit) (Or.inl rfl))
                · cases hs
              · split at hs
                · split at hs
                  · next hlit => cases hs; exact Or.inr (jsonFinishVal_core_inv hinv (by decide)
                      (by omega) (jsonMatchLit_len_le hlit) (Or.inl rfl))
                  · cases hs
                · split at hs
                  · cases hx : jsonScanNumberAt bs (jsonSkipWsAt bs st.pos) with
                    | none => simp [hx] at hs
                    | some p2 =>
                        simp [hx] at hs; cases hs; have ⟨hgt, hle2⟩ := jsonScanNumberAt_gt hx
                        exact Or.inr (jsonFinishVal_core_inv hinv (by decide) (by omega) hle2
                          (Or.inl rfl))
                  · cases hs
    · cases hs
  · split at hs
    · cases hstkEq : st.stk with
      | nil => simp [hstkEq] at hs; rcases hs with ⟨_, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
      | cons frm rest =>
          simp [hstkEq] at hs; rcases hs with ⟨hpLt, hs⟩
          have hcapR : rest.length ≤ maxCap := by rw [hstkEq] at hcap; simp at hcap; omega
          have hstkR : rest.length ≤ jsonSkipWsAt bs st.pos + 1 := by
            rw [hstkEq] at hstk; simp at hstk; omega
          have hfsR : ∀ f ∈ rest, f = jsonFrmArr ∨ f = jsonFrmObj :=
            fun f hf => hfs f (by rw [hstkEq]; simp [hf])
          have hcapF : (frm :: rest).length ≤ maxCap := hstkEq ▸ hcap
          have hstkF : (frm :: rest).length ≤ jsonSkipWsAt bs st.pos + 1 :=
            hstkEq ▸ Nat.le_trans hstk (Nat.le_trans hgeP (Nat.le_succ _))
          have hfsF : ∀ f ∈ frm :: rest, f = jsonFrmArr ∨ f = jsonFrmObj := hstkEq ▸ hfs
          have hposLt1 : st.pos < jsonSkipWsAt bs st.pos + 1 := Nat.lt_succ_of_le hgeP
          have hvc1 : st.valCount ≤ jsonSkipWsAt bs st.pos + 1 :=
            Nat.le_trans hvc (Nat.le_trans hgeP (Nat.le_succ _))
          have hmd1 : st.maxDepth ≤ jsonSkipWsAt bs st.pos + 1 :=
            Nat.le_trans hmd (Nat.le_trans hgeP (Nat.le_succ _))
          split at hs
          · split at hs
            · cases hs; exact Or.inr ⟨hd, hposLt1, jsonCoreInv_step hd hpLt (Or.inr (Or.inl rfl))
                hcapR hstkR hvc1 hmd1 hrk hfsR⟩
            · split at hs
              · cases hs; exact Or.inr ⟨hd, hposLt1, jsonCoreInv_step hd hpLt (Or.inl rfl)
                  hcapF hstkF hvc1 hmd1 hrk hfsF⟩
              · cases hs
          · split at hs
            · cases hs; exact Or.inr ⟨hd, hposLt1, jsonCoreInv_step hd hpLt (Or.inr (Or.inl rfl))
                hcapR hstkR hvc1 hmd1 hrk hfsR⟩
            · split at hs
              · cases hs; exact Or.inr ⟨hd, hposLt1, jsonCoreInv_step hd hpLt (Or.inr (Or.inr rfl))
                  hcapF hstkF hvc1 hmd1 hrk hfsF⟩
              · cases hs
    · cases hx : jsonScanStringAt bs (jsonSkipWsAt bs st.pos) with
      | none => simp [hx] at hs
      | some p2 =>
          simp [hx] at hs; have ⟨hgt2, _⟩ := jsonScanStringAt_gt hx
          have hp3ge := jsonSkipWsAt_ge bs p2; rcases hs with ⟨⟨hp3lt, _⟩, rfl⟩
          have hp23 : st.pos < jsonSkipWsAt bs p2 + 1 := Nat.lt_succ_of_lt
            (Nat.lt_trans (Nat.lt_succ_of_le hgeP) (Nat.lt_of_lt_of_le hgt2 hp3ge))
          have hp23le := Nat.le_of_lt hp23
          exact Or.inr ⟨hd, hp23, jsonCoreInv_step hd hp3lt (Or.inl rfl) hcap
            (Nat.le_trans hstk hp23le) (Nat.le_trans hvc hp23le) (Nat.le_trans hmd hp23le) hrk hfs⟩

theorem jsonRun_fuel_irrel {maxCap : Nat} {bs : List UInt8} :
    ∀ f1 f2 st, JsonCoreInv maxCap bs st →
      bs.length - st.pos + 2 ≤ f1 → bs.length - st.pos + 2 ≤ f2 →
      jsonRun maxCap bs f1 st = jsonRun maxCap bs f2 st
  | 0, _, _, _, h1, _ => by omega
  | _, 0, _, _, _, h2 => by omega
  | f1 + 1, f2 + 1, st, hinv, h1, h2 => by
      unfold jsonRun
      cases hs : jsonStep maxCap bs st with
      | none => rfl
      | some st' =>
          rcases jsonStep_core_inv hinv hs with ⟨hd, _⟩ | ⟨hd, hgt, hinv'⟩
          · simp [hd]
          · simp only [hd, Bool.false_eq_true, ↓reduceIte]
            have hle' := hinv'.2.1
            exact jsonRun_fuel_irrel f1 f2 st' hinv' (by omega) (by omega)

theorem jsonRun_step_none {maxCap : Nat} {bs : List UInt8} {st : JsonScanSt}
    (hnone : jsonStep maxCap bs st = none) :
    jsonRun maxCap bs (bs.length - st.pos + 2) st = none := by unfold jsonRun; rw [hnone]

theorem jsonRun_step_done {maxCap : Nat} {bs : List UInt8} {st st' : JsonScanSt}
    (hstep : jsonStep maxCap bs st = some st') (hd : st'.done = true) :
    jsonRun maxCap bs (bs.length - st.pos + 2) st =
      some (st'.valCount, st'.maxDepth, st'.rootKind) := by unfold jsonRun; simp [hstep, hd]

theorem jsonRun_step_cont {maxCap : Nat} {bs : List UInt8} {st st' : JsonScanSt}
    (hinv : JsonCoreInv maxCap bs st) (hstep : jsonStep maxCap bs st = some st')
    (hd : st'.done = false) (hgt : st.pos < st'.pos) (hinv' : JsonCoreInv maxCap bs st') :
    jsonRun maxCap bs (bs.length - st.pos + 2) st =
      jsonRun maxCap bs (bs.length - st'.pos + 2) st' := by
  unfold jsonRun; simp only [hstep, hd, Bool.false_eq_true, ↓reduceIte]
  have := hinv.2.1; have := hinv'.2.1
  exact jsonRun_fuel_irrel (bs.length - st.pos + 1) (bs.length - st'.pos + 2) st' hinv'
    (by omega) (by omega)

theorem jsonStackMem_top {frm : UInt8} {rest wb : List UInt8}
    (h : JsonStackMem (frm :: rest) wb) : rest.length < wb.length ∧
      wb[rest.length]'(by obtain ⟨hl, _⟩ := h; simp at hl; omega) = frm := by
  rcases h with ⟨hl, ht⟩; simp only [List.length_cons, List.reverse_cons] at hl ht
  have hlt : rest.length < wb.length := by omega
  have hq := congrArg (fun xs : List UInt8 => xs[rest.length]?) ht
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlt,
    List.getElem?_eq_getElem (by simp)] at hq
  exact ⟨hlt, by rw [Option.some.inj hq]; simp⟩

theorem jsonStackMem_pop {frm : UInt8} {rest wb : List UInt8}
    (h : JsonStackMem (frm :: rest) wb) : JsonStackMem rest wb := by
  rcases h with ⟨hl, ht⟩; simp only [List.length_cons, List.reverse_cons] at hl ht
  have := congrArg (List.take rest.length) ht
  rw [List.take_take, Nat.min_eq_left (by omega)] at this
  exact ⟨by omega, by rw [this, List.take_left' (by simp)]⟩

theorem jsonStackMem_push {stk wb wb' : List UInt8} {frm : UInt8}
    (h : JsonStackMem stk wb) (hlt : stk.length < wb.length)
    (hwb' : wb' = wb.take stk.length ++ [frm] ++ wb.drop (stk.length + 1)) :
    wb'.length = wb.length ∧ JsonStackMem (frm :: stk) wb' := by
  rcases h with ⟨_, ht⟩
  have hlen : wb'.length = wb.length := by
    rw [hwb']; simp [List.length_append, List.length_take_of_le (Nat.le_of_lt hlt),
      List.length_drop]; omega
  refine ⟨hlen, by simp [hlen]; omega, ?_⟩
  simp only [List.length_cons, List.reverse_cons]
  rw [hwb', List.take_left' (by simp [List.length_take_of_le (Nat.le_of_lt hlt)]), ht]

private theorem list_take_splice_prefix {xs v w : List UInt8} {k : Nat}
    (hk : k + v.length ≤ xs.length) (hxs : xs.take k = w) :
    (xs.take k ++ v ++ xs.drop (k + v.length)).length = xs.length ∧
    (xs.take k ++ v ++ xs.drop (k + v.length)).take (k + v.length) = w ++ v := by
  have h1 : (xs.take k).length = k := List.length_take_of_le (by omega)
  exact ⟨by simp [List.length_append, h1, List.length_drop]; omega,
    by rw [List.take_left' (by simp [List.length_append, h1]), hxs]⟩

theorem jsonOutBs_three_i64 {outBs out1 out2 out3 : List UInt8} {a b c : BitVec 64}
    (h24 : 24 ≤ outBs.length)
    (h1 : out1 = outBs.take 0 ++ Int.toBytes 8 a.toInt ++ outBs.drop (0 + 8))
    (h2 : out2 = out1.take 8 ++ Int.toBytes 8 b.toInt ++ out1.drop (8 + 8))
    (h3 : out3 = out2.take 16 ++ Int.toBytes 8 c.toInt ++ out2.drop (16 + 8)) :
    out3.length = outBs.length ∧ out3.take 24 = bytesOf (t := i64) [a, b, c] := by
  have ha := Int.toBytes_length 8 a.toInt; have hb := Int.toBytes_length 8 b.toInt
  have hc := Int.toBytes_length 8 c.toInt
  rw [show (0 + 8 : Nat) = 0 + (Int.toBytes 8 a.toInt).length by rw [ha]] at h1
  rw [show (8 + 8 : Nat) = 8 + (Int.toBytes 8 b.toInt).length by rw [hb]] at h2
  rw [show (16 + 8 : Nat) = 16 + (Int.toBytes 8 c.toInt).length by rw [hc]] at h3
  have ⟨hl1, ht1⟩ := list_take_splice_prefix (xs := outBs) (k := 0) (v := Int.toBytes 8 a.toInt)
    (w := []) (by omega) rfl
  rw [← h1] at hl1 ht1
  have ⟨hl2, ht2⟩ := list_take_splice_prefix (xs := out1) (k := 8) (v := Int.toBytes 8 b.toInt)
    (w := Int.toBytes 8 a.toInt) (by omega) (by simpa [ha] using ht1)
  rw [← h2] at hl2 ht2
  have ⟨hl3, ht3⟩ := list_take_splice_prefix (xs := out2) (k := 16) (v := Int.toBytes 8 c.toInt)
    (w := Int.toBytes 8 a.toInt ++ Int.toBytes 8 b.toInt) (by omega) (by simpa [hb] using ht2)
  rw [← h3] at hl3 ht3; rw [bytesOf_three_i64]
  exact ⟨hl3.trans (hl2.trans hl1), by simpa [hc, List.append_assoc] using ht3⟩

theorem bv64_add_ofNat {n k : Nat} (hnk : n + k < 2 ^ 64) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 k = BitVec.ofNat 64 (n + k) :=
  BitVec.eq_of_toNat_eq (by
    simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnk,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right n k) hnk),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left k n) hnk)])

theorem bv64_sub1_ofNat {n : Nat} (hn : 0 < n) (hn64 : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  have hbn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  apply BitVec.eq_of_toNat_eq
  rw [bv64_sub_toNat (by rw [hbn]; exact hn), hbn, show (1#64 : BitVec 64).toNat = 1 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hn64)]

theorem bv64_nextRk_eq {rk kind : Nat} (hrk : rk ≤ 6) (_hk : kind ≤ 6) :
    (if BitVec.ofNat 64 rk == 0#64 then BitVec.ofNat 64 kind else BitVec.ofNat 64 rk) =
      BitVec.ofNat 64 (if rk == 0 then kind else rk) := by
  by_cases h0 : rk = 0
  · subst h0; simp
  · have hne : (BitVec.ofNat 64 rk == 0#64) = false := beq_false_of_ne (fun h => h0 (by
      have := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hrk (by decide))] at this))
    simp [h0, hne]

theorem bv64_max_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if BitVec.ofNat 64 b < BitVec.ofNat 64 a then BitVec.ofNat 64 a else BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (if b > a then b else a) := by
  by_cases hlt : b < a
  · have hbv : BitVec.ofNat 64 b < BitVec.ofNat 64 a := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ha]; exact hlt
    simp [hbv, show ¬ b > a by omega]
  · have hbv : ¬ BitVec.ofNat 64 b < BitVec.ofNat 64 a := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ha]; exact hlt
    by_cases heq : b = a
    · subst heq; simp
    · simp [hbv, show b > a by omega]

theorem store_u8_one :
    Int.toBytes 1 (BitVec.setWidth 8 (1#64 : BitVec 64)).toInt = [jsonFrmObj] := by
  simpa [jsonMode_vals] using u8_setWidth1_toBytes 1

theorem store_u8_zero :
    Int.toBytes 1 (BitVec.setWidth 8 (0#64 : BitVec 64)).toInt = [jsonFrmArr] := by
  simpa [jsonMode_vals] using u8_setWidth1_toBytes 0

@[expose] def jsonAtomKindNat (b : UInt8) : Nat :=
  if b == 0x22 then jsonKindStr
  else if b == 0x74 || b == 0x66 then jsonKindBool
  else if b == 0x6e then jsonKindNull else jsonKindNum

theorem jsonAtomKindNat_le6 (b : UInt8) : jsonAtomKindNat b ≤ 6 := by
  unfold jsonAtomKindNat
  split <;> try split <;> try split
  all_goals simp [jsonMode_vals]

theorem jsonAtomKind_toNat (b : UInt8) :
    BitVec.ofNat 64 (if BitVec.ofNat 64 b.toNat == 34#64 then jsonKindStr
      else if BitVec.ofNat 64 b.toNat == 116#64 || BitVec.ofNat 64 b.toNat == 102#64 then
        jsonKindBool
      else if BitVec.ofNat 64 b.toNat == 110#64 then jsonKindNull else jsonKindNum) =
      BitVec.ofNat 64 (jsonAtomKindNat b) := by
  have hb64 := Nat.lt_trans b.toNat_lt (by decide : 256 < 2 ^ 64)
  have hbeq (k : UInt8) : (BitVec.ofNat 64 b.toNat == BitVec.ofNat 64 k.toNat) = (b == k) := by
    have hk64 := Nat.lt_trans k.toNat_lt (by decide : 256 < 2 ^ 64)
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, ← UInt8.toNat_inj]
    exact ⟨fun h => by
        have := congrArg BitVec.toNat h
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt hk64] using this,
      fun h => BitVec.eq_of_toNat_eq (by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64, h])⟩
  change BitVec.ofNat 64 (if (BitVec.ofNat 64 b.toNat == BitVec.ofNat 64 (0x22 : UInt8).toNat) then
      jsonKindStr
    else if (BitVec.ofNat 64 b.toNat == BitVec.ofNat 64 (0x74 : UInt8).toNat) ||
        (BitVec.ofNat 64 b.toNat == BitVec.ofNat 64 (0x66 : UInt8).toNat) then jsonKindBool
    else if (BitVec.ofNat 64 b.toNat == BitVec.ofNat 64 (0x6e : UInt8).toNat) then
      jsonKindNull else jsonKindNum) = BitVec.ofNat 64 (jsonAtomKindNat b)
  rw [hbeq 0x22, hbeq 0x74, hbeq 0x66, hbeq 0x6e]; rfl

theorem jsonScanAtomPos_gt {bs : List UInt8} {pos endPos : Nat}
    (h : jsonScanAtomPos bs pos = some endPos) : pos < endPos ∧ endPos ≤ bs.length := by
  unfold jsonScanAtomPos at h
  by_cases hp : pos < bs.length
  · simp only [hp, ↓reduceDIte] at h
    by_cases h34 : bs[pos] = 0x22
    · simp only [h34, BEq.refl, ↓reduceIte] at h
      have ⟨hgt, hle⟩ := jsonScanStringAt_gt h; exact ⟨Nat.lt_of_succ_lt hgt, hle⟩
    · simp only [beq_false_of_ne h34, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h116 : bs[pos] = 0x74
      · simp only [h116, BEq.refl, ↓reduceIte] at h; split at h
        · next hm => cases h; exact ⟨by omega, jsonMatchLit_len_le hm⟩
        · cases h
      · simp only [beq_false_of_ne h116, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h102 : bs[pos] = 0x66
        · simp only [h102, BEq.refl, ↓reduceIte] at h; split at h
          · next hm => cases h; exact ⟨by omega, jsonMatchLit_len_le hm⟩
          · cases h
        · simp only [beq_false_of_ne h102, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h110 : bs[pos] = 0x6e
          · simp only [h110, BEq.refl, ↓reduceIte] at h; split at h
            · next hm => cases h; exact ⟨by omega, jsonMatchLit_len_le hm⟩
            · cases h
          · simp only [beq_false_of_ne h110, Bool.false_eq_true, ↓reduceIte] at h; split at h
            · exact jsonScanNumberAt_gt h
            · cases h
  · simp [hp] at h

theorem jsonStep_atom_eq {maxCap : Nat} {bs : List UInt8} {st : JsonScanSt}
    (hm : st.mode = jsonModeVal) (hp : jsonSkipWsAt bs st.pos < bs.length)
    (h7b : bs[jsonSkipWsAt bs st.pos]'hp ≠ 0x7b) (h5b : bs[jsonSkipWsAt bs st.pos]'hp ≠ 0x5b) :
    jsonStep maxCap bs st =
      match jsonScanAtomPos bs (jsonSkipWsAt bs st.pos) with
      | none => none
      | some p2 =>
        some (jsonFinishVal st p2 (jsonAtomKindNat (bs[jsonSkipWsAt bs st.pos]'hp)) false) := by
  unfold jsonStep jsonScanAtomPos jsonAtomKindNat
  simp only [hm, BEq.refl, ↓reduceIte, hp, ↓reduceDIte,
    beq_false_of_ne h7b, beq_false_of_ne h5b, Bool.false_eq_true]
  by_cases h34 : bs[jsonSkipWsAt bs st.pos]'hp = 0x22
  · simp only [h34, BEq.refl, ↓reduceIte]
    cases jsonScanStringAt bs (jsonSkipWsAt bs st.pos) <;> rfl
  · simp only [beq_false_of_ne h34, Bool.false_eq_true, ↓reduceIte]
    by_cases h116 : bs[jsonSkipWsAt bs st.pos]'hp = 0x74
    · simp only [h116, BEq.refl, ↓reduceIte]; split <;> rfl
    · simp only [beq_false_of_ne h116, Bool.false_eq_true, ↓reduceIte]
      by_cases h102 : bs[jsonSkipWsAt bs st.pos]'hp = 0x66
      · simp only [h102, BEq.refl, ↓reduceIte]; split <;> rfl
      · simp only [beq_false_of_ne h102, Bool.false_eq_true, ↓reduceIte]
        by_cases h110 : bs[jsonSkipWsAt bs st.pos]'hp = 0x6e
        · simp only [h110, BEq.refl, ↓reduceIte]; split <;> rfl
        · simp only [beq_false_of_ne h110, Bool.false_eq_true, ↓reduceIte]; split
          · cases jsonScanNumberAt bs (jsonSkipWsAt bs st.pos) <;> rfl
          · rfl

@[expose] def JsonCoreInvMem (workCap srcLen srcPtr workPtr : BitVec 64)
    (src wb : List UInt8) (R' : Mem 64 → Prop) (runTarget : Option (Nat × Nat × Nat))
    (vars : Tup Val [i64, i64, i64, i64, i64, i64]) (m : Mem 64) : Prop :=
  let (pos, mode, sp, vc, md, rk, _) := vars
  let bs := src.take srcLen.toNat
  ∃ (st : JsonScanSt) (wbCur : List UInt8),
    pos = BitVec.ofNat 64 st.pos ∧ mode = BitVec.ofNat 64 st.mode ∧
    sp = BitVec.ofNat 64 st.stk.length ∧ vc = BitVec.ofNat 64 st.valCount ∧
    md = BitVec.ofNat 64 st.maxDepth ∧ rk = BitVec.ofNat 64 st.rootKind ∧
    JsonCoreInv workCap.toNat bs st ∧ JsonStackMem st.stk wbCur ∧ wbCur.length = wb.length ∧
    jsonRun workCap.toNat bs (bs.length - st.pos + 2) st = runTarget ∧
    (bytes srcPtr src ⋆ bytes workPtr wbCur ⋆ R') m

@[expose] def JsonCoreNext (workCap srcLen srcPtr workPtr : BitVec 64)
    (src wb : List UInt8) (R' : Mem 64 → Prop) (posPrev : Nat)
    (runTarget : Option (Nat × Nat × Nat))
    (vars : Tup Val [i64, i64, i64, i64, i64, i64]) (m : Mem 64) : Prop :=
  let (pos, mode, sp, vc, md, rk, _) := vars
  let bs := src.take srcLen.toNat
  ∃ (st' : JsonScanSt) (wb' : List UInt8),
    pos = BitVec.ofNat 64 st'.pos ∧ mode = BitVec.ofNat 64 st'.mode ∧
    sp = BitVec.ofNat 64 st'.stk.length ∧ vc = BitVec.ofNat 64 st'.valCount ∧
    md = BitVec.ofNat 64 st'.maxDepth ∧ rk = BitVec.ofNat 64 st'.rootKind ∧
    posPrev < st'.pos ∧ JsonCoreInv workCap.toNat bs st' ∧ JsonStackMem st'.stk wb' ∧
    wb'.length = wb.length ∧ jsonRun workCap.toNat bs (bs.length - st'.pos + 2) st' = runTarget ∧
    (bytes srcPtr src ⋆ bytes workPtr wb' ⋆ R') m

theorem stMode_eq_0 {m : Nat}
    (hm : m = jsonModeVal ∨ m = jsonModeAfter ∨ m = jsonModeObjKey)
    (h : BitVec.ofNat 64 m = 0#64) : m = jsonModeVal := by
  have hm64 : m < 2 ^ 64 := by rcases hm with rfl | rfl | rfl <;> decide
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64] at this

theorem stMode_eq_1 {m : Nat}
    (hm : m = jsonModeVal ∨ m = jsonModeAfter ∨ m = jsonModeObjKey)
    (h : BitVec.ofNat 64 m = 1#64) : m = jsonModeAfter := by
  have hm64 : m < 2 ^ 64 := by rcases hm with rfl | rfl | rfl <;> decide
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64] at this

theorem stMode_eq_2 {m : Nat}
    (hm : m = jsonModeVal ∨ m = jsonModeAfter ∨ m = jsonModeObjKey)
    (h0 : BitVec.ofNat 64 m ≠ 0#64) (h1 : BitVec.ofNat 64 m ≠ 1#64) : m = jsonModeObjKey := by
  rcases hm with rfl | rfl | rfl
  · exact absurd rfl h0
  · exact absurd rfl h1
  · rfl

theorem jsonCore_fail {maxCap : Nat} {src wb : List UInt8}
    {srcPtr srcLen workPtr : BitVec 64} {R' : Mem 64 → Prop} {Q : Post [i64]}
    {st : JsonScanSt} {wbCur : List UInt8} {m : Mem 64}
    (hnone : jsonStep maxCap (src.take srcLen.toNat) st = none)
    (hrunEq : jsonRun maxCap (src.take srcLen.toNat)
        ((src.take srcLen.toNat).length - st.pos + 2) st =
      jsonScanStatsSpec maxCap (src.take srcLen.toNat))
    (hwbLen : wbCur.length = wb.length)
    (hm : (bytes srcPtr src ⋆ bytes workPtr wbCur ⋆ R') m)
    (hQ : ∀ wb' m', wb'.length = wb.length →
      jsonScanStatsSpec maxCap (src.take srcLen.toNat) = none →
      (bytes srcPtr src ⋆ bytes workPtr wb' ⋆ R') m' → Q (0#64, ()) m') :
    Q (0#64, ()) m :=
  hQ wbCur m hwbLen (hrunEq.symm.trans (jsonRun_step_none hnone)) hm

theorem jsonCore_finish_step {workCap srcLen srcPtr workPtr : BitVec 64}
    {src wb : List UInt8} {R' : Mem 64 → Prop} {st : JsonScanSt} {wbCur : List UInt8}
    {nextPos kind : Nat} {emptyCont : Bool} {m : Mem 64}
    (hinv : JsonCoreInv workCap.toNat (src.take srcLen.toNat) st)
    (hstk : JsonStackMem st.stk wbCur) (hwbLen : wbCur.length = wb.length)
    (hrunEq : jsonRun workCap.toNat (src.take srcLen.toNat)
        ((src.take srcLen.toNat).length - st.pos + 2) st =
      jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
    (hstep : jsonStep workCap.toNat (src.take srcLen.toNat) st =
      some (jsonFinishVal st nextPos kind emptyCont))
    (hk : kind ≤ 6) (hposGt : st.pos < nextPos)
    (hnextLe : nextPos ≤ (src.take srcLen.toNat).length)
    (hpos2 : emptyCont = false ∨ st.pos + 2 ≤ nextPos)
    (hm : (bytes srcPtr src ⋆ bytes workPtr wbCur ⋆ R') m) :
    JsonCoreNext workCap srcLen srcPtr workPtr src wb R' st.pos
      (jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
      (BitVec.ofNat 64 nextPos, BitVec.ofNat 64 1, BitVec.ofNat 64 st.stk.length,
       BitVec.ofNat 64 (st.valCount + 1),
       BitVec.ofNat 64 (if emptyCont && (st.stk.length + 1 > st.maxDepth) then
         st.stk.length + 1 else st.maxDepth),
       BitVec.ofNat 64 (if st.rootKind == 0 then kind else st.rootKind), ()) m := by
  have ⟨hd', hgt', hinv'⟩ := jsonFinishVal_core_inv hinv hk hposGt hnextLe hpos2
  have hrc := jsonRun_step_cont hinv hstep hd' hgt' hinv'
  exact ⟨jsonFinishVal st nextPos kind emptyCont, wbCur,
    rfl, by simp [jsonFinishVal, jsonMode_vals], rfl, rfl, rfl, rfl,
    hgt', hinv', hstk, hwbLen, hrc.symm.trans hrunEq, hm⟩

theorem jsonCore_push_step {workCap srcLen srcPtr workPtr : BitVec 64}
    {src wb wb' : List UInt8} {R' : Mem 64 → Prop} {st st' : JsonScanSt} {wbCur : List UInt8}
    {frm : UInt8} {nextPos nextMode kind : Nat} {m : Mem 64}
    (hinv : JsonCoreInv workCap.toNat (src.take srcLen.toNat) st)
    (hstk : JsonStackMem st.stk wbCur) (hwbLen : wbCur.length = wb.length)
    (hrunEq : jsonRun workCap.toNat (src.take srcLen.toNat)
        ((src.take srcLen.toNat).length - st.pos + 2) st =
      jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
    (hstep : jsonStep workCap.toNat (src.take srcLen.toNat) st = some st')
    (hpush : jsonPushFrame workCap.toNat st frm nextPos nextMode kind = some st')
    (hfrm : frm = jsonFrmArr ∨ frm = jsonFrmObj)
    (hmode : nextMode = jsonModeVal ∨ nextMode = jsonModeObjKey)
    (hk : kind ≤ 6) (hposGt : st.pos < nextPos)
    (hnextLe : nextPos ≤ (src.take srcLen.toNat).length)
    (hltWb : st.stk.length < wbCur.length)
    (hwb' : wb' = wbCur.take st.stk.length ++ [frm] ++ wbCur.drop (st.stk.length + 1))
    (hm : (bytes srcPtr src ⋆ bytes workPtr wb' ⋆ R') m) :
    JsonCoreNext workCap srcLen srcPtr workPtr src wb R' st.pos
      (jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
      (BitVec.ofNat 64 nextPos, BitVec.ofNat 64 nextMode,
       BitVec.ofNat 64 (st.stk.length + 1), BitVec.ofNat 64 (st.valCount + 1),
       BitVec.ofNat 64 (if st.stk.length + 1 > st.maxDepth then st.stk.length + 1 else
         st.maxDepth),
       BitVec.ofNat 64 (if st.rootKind == 0 then kind else st.rootKind), ()) m := by
  have ⟨hd', hgt', hinv'⟩ := jsonPushFrame_core_inv hinv hfrm hmode hk hposGt hnextLe hpush
  have ⟨hwbLen', hstk'⟩ := jsonStackMem_push hstk hltWb hwb'
  have hrc := jsonRun_step_cont hinv hstep hd' hgt' hinv'
  have hstEq : st' = ⟨nextPos, nextMode, frm :: st.stk, st.valCount + 1,
      if (frm :: st.stk).length > st.maxDepth then (frm :: st.stk).length else st.maxDepth,
      if st.rootKind == 0 then kind else st.rootKind, st.done⟩ := by
    unfold jsonPushFrame jsonRecordVal at hpush; split at hpush <;> cases hpush; rfl
  subst hstEq
  exact ⟨_, wb', rfl, rfl, rfl, rfl, rfl, rfl, hgt', hinv', hstk', hwbLen'.trans hwbLen,
    hrc.symm.trans hrunEq, hm⟩

theorem jsonCore_plain_step {workCap srcLen srcPtr workPtr : BitVec 64}
    {src wb : List UInt8} {R' : Mem 64 → Prop} {st st' : JsonScanSt} {wbCur : List UInt8}
    {m : Mem 64}
    (hinv : JsonCoreInv workCap.toNat (src.take srcLen.toNat) st)
    (hwbLen : wbCur.length = wb.length)
    (hrunEq : jsonRun workCap.toNat (src.take srcLen.toNat)
        ((src.take srcLen.toNat).length - st.pos + 2) st =
      jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
    (hstep : jsonStep workCap.toNat (src.take srcLen.toNat) st = some st')
    (hd' : st'.done = false) (hgt : st.pos < st'.pos)
    (hinv' : JsonCoreInv workCap.toNat (src.take srcLen.toNat) st')
    (hstk' : JsonStackMem st'.stk wbCur)
    (hm : (bytes srcPtr src ⋆ bytes workPtr wbCur ⋆ R') m) :
    JsonCoreNext workCap srcLen srcPtr workPtr src wb R' st.pos
      (jsonScanStatsSpec workCap.toNat (src.take srcLen.toNat))
      (BitVec.ofNat 64 st'.pos, BitVec.ofNat 64 st'.mode, BitVec.ofNat 64 st'.stk.length,
       BitVec.ofNat 64 st'.valCount, BitVec.ofNat 64 st'.maxDepth,
       BitVec.ofNat 64 st'.rootKind, ()) m :=
  ⟨st', wbCur, rfl, rfl, rfl, rfl, rfl, rfl, hgt, hinv', hstk', hwbLen,
    (jsonRun_step_cont hinv hstep hd' hgt hinv').symm.trans hrunEq, hm⟩

theorem jsonLtLen_of_not_le {src : List UInt8} {srcLen : BitVec 64} {q : Nat}
    (hlen : srcLen.toNat ≤ src.length) (hltMax : srcLen.toNat < 2 ^ 64 - 1)
    (hqLe : q ≤ srcLen.toNat)
    (hc : ¬ srcLen.toNat ≤ jsonSkipWsAt (src.take srcLen.toNat) q % 2 ^ 64) :
    let bs := src.take srcLen.toNat
    let p := jsonSkipWsAt bs q
    p < srcLen.toNat ∧ p < bs.length ∧ p < src.length ∧ p < 2 ^ 64 - 1 := by
  have hbsLen : (src.take srcLen.toNat).length = srcLen.toNat := List.length_take_of_le hlen
  have hpLe := jsonSkipWsAt_le (src.take srcLen.toNat) q (by rw [hbsLen]; exact hqLe)
  rw [hbsLen] at hpLe
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hpLe srcLen.isLt)] at hc
  have hpLt := Nat.lt_of_not_le hc
  exact ⟨hpLt, by rw [hbsLen]; exact hpLt, Nat.lt_of_lt_of_le hpLt hlen, Nat.lt_trans hpLt hltMax⟩

theorem jsonGeLen_of_le {src : List UInt8} {srcLen : BitVec 64} {q : Nat}
    (hlen : srcLen.toNat ≤ src.length) (_hltMax : srcLen.toNat < 2 ^ 64 - 1)
    (hqLe : q ≤ srcLen.toNat)
    (hc : srcLen.toNat ≤ jsonSkipWsAt (src.take srcLen.toNat) q % 2 ^ 64) :
    ¬ jsonSkipWsAt (src.take srcLen.toNat) q < (src.take srcLen.toNat).length := by
  have hbsLen : (src.take srcLen.toNat).length = srcLen.toNat := List.length_take_of_le hlen
  have hpLe := jsonSkipWsAt_le (src.take srcLen.toNat) q (by rw [hbsLen]; exact hqLe)
  rw [hbsLen] at hpLe
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hpLe srcLen.isLt)] at hc
  rw [hbsLen]; exact Nat.not_lt.mpr hc

theorem jsonCap_ge_of_le {workCap : BitVec 64} {n : Nat} (hn : n < 2 ^ 64)
    (hc : workCap.toNat ≤ n % 2 ^ 64) : ¬ n < workCap.toNat := by
  rw [Nat.mod_eq_of_lt hn] at hc; exact Nat.not_lt.mpr hc

theorem jsonCap_lt_of_not_le {workCap : BitVec 64} {n : Nat} (hn : n < 2 ^ 64)
    (hc : ¬ workCap.toNat ≤ n % 2 ^ 64) : n < workCap.toNat := by
  rw [Nat.mod_eq_of_lt hn] at hc; exact Nat.lt_of_not_le hc

end

end LeanQbe.T.Examples.Codecs
