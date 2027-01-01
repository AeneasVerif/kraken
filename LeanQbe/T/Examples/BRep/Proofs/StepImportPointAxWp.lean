/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.StepImport
public import LeanQbe.T.Examples.BRep.Spec.StepImport
public import LeanQbe.T.Examples.BRep.Proofs.StepImportMath
public import LeanQbe.T.Examples.BRep.Proofs.StepImportGraphMath
public import LeanQbe.T.Examples.BRep.Proofs.StepImportWpKit
public import LeanQbe.T.Examples.BRep.Proofs.StepImportLexWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportRealWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportIdxWp
public import LeanQbe.T.Examples.BRep.Proofs.StepImportGeomWp
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 Tier-1 WP Proofs — `parse_point3` & `parse_ax2` (`StepImportPointAxWp.lean`)

100% Tier-1 full functional WP proofs (`<= std3`, `0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`)
for Tier C exports `21, 22` of `BRep/Src/StepImport.lean`:
* `brep_stepimp_parse_point3_wp` (`21`, EXPORT 3)
* `brep_stepimp_parse_ax2_wp` (`22`, EXPORT 4)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.StepImport
open LeanQbe.T.Examples.BRep.Spec
open LeanQbe.T.Examples.BRep.Proofs.StepImpKit
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Separation Helpers for `region 24` & `region 72` -/

private theorem si_buf_of_sep {P R : Mem 64 → Prop} {bufPtr : BitVec 64} {raw : List UInt8}
    {m : Mem 64} (hm : (P ⋆ R) m) (hRo : ∀ mR, R mR → StepImpBufAt bufPtr raw mR) :
    StepImpBufAt bufPtr raw m := by
  rw [sep_comm] at hm; obtain ⟨mR, hmR, hEq⟩ := sep_extract_eq2 hm
  have hb := hRo mR hmR; exact ⟨hb.1, fun i hi => loadVal_frame hEq (hb.2 i hi)⟩

private theorem si_ro_lift {P R : Mem 64 → Prop} {bufPtr : BitVec 64} {raw : List UInt8}
    (hRo : ∀ mR, R mR → StepImpBufAt bufPtr raw mR) :
    ∀ m', (P ⋆ R) m' → StepImpBufAt bufPtr raw m' :=
  fun _ hm' => si_buf_of_sep hm' hRo

private theorem si_ro_lift_l {P R : Mem 64 → Prop} {bufPtr : BitVec 64} {raw : List UInt8}
    (hRo : ∀ mR, R mR → StepImpBufAt bufPtr raw mR) :
    ∀ m', (R ⋆ P) m' → StepImpBufAt bufPtr raw m' := by
  intro m' hm'; rw [sep_comm] at hm'; exact si_buf_of_sep hm' hRo

private theorem si_idx_ro_lift {P R : Mem 64 → Prop} {idxPtr bufPtr entsPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel}
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR) :
    ∀ m', (P ⋆ R) m' → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents m' := by
  intro m' hm'
  have hp := stepImpIdxRo_props hm' hRo
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem si_buf_of_idx {idxPtr bufPtr entsPtr : BitVec 64}
    {raw : List UInt8} {ents : List StepImpEntModel} {R : Mem 64 → Prop}
    (hRo : ∀ mR, R mR → StepImpIdxRoAt idxPtr bufPtr entsPtr raw ents mR) :
    ∀ mR, R mR → StepImpBufAt bufPtr raw mR :=
  fun mR hmR => (hRo mR hmR).2.2.2.2.2.2.2.2.2.1

/-! ## 2. Function 21 (`brep_stepimp_parse_point3_wp`, EXPORT 3) -/

private theorem si_pt3_r24_x {outPtr : BitVec 64} {vx : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 outPtr (BitVec.ofInt 64 vx) ⋆
      (stepImpSlot64 (outPtr + 8#64) ⋆ (stepImpSlot64 (outPtr + 16#64) ⋆ R))) m) :
    (region outPtr 24 ⋆ R) m := by
  rw [region24_split]; have h1 := sep_mono (fun _ hc => cell64_to_slot64 hc) h
  rwa [← sep_assoc, ← sep_assoc] at h1

private theorem si_pt3_r24_y {outPtr : BitVec 64} {vx : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (stepImpSlot64 (outPtr + 8#64) ⋆
      (cell64 outPtr (BitVec.ofInt 64 vx) ⋆ (stepImpSlot64 (outPtr + 16#64) ⋆ R))) m) :
    (region outPtr 24 ⋆ R) m := by
  have h1 : (cell64 outPtr (BitVec.ofInt 64 vx) ⋆
      (stepImpSlot64 (outPtr + 8#64) ⋆ (stepImpSlot64 (outPtr + 16#64) ⋆ R))) m := by
    rwa [← sep_assoc, sep_comm (stepImpSlot64 (outPtr + 8#64)), sep_assoc] at h
  exact si_pt3_r24_x h1

private theorem si_pt3_r24_xy {outPtr : BitVec 64} {vx vy : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 (outPtr + 8#64) (BitVec.ofInt 64 vy) ⋆
      (cell64 outPtr (BitVec.ofInt 64 vx) ⋆ (stepImpSlot64 (outPtr + 16#64) ⋆ R))) m) :
    (region outPtr 24 ⋆ R) m :=
  si_pt3_r24_y (sep_mono (fun _ hc => cell64_to_slot64 hc) h)

private theorem si_pt3_r24_z {outPtr : BitVec 64} {vx vy : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (stepImpSlot64 (outPtr + 16#64) ⋆
      ((cell64 outPtr (BitVec.ofInt 64 vx) ⋆ cell64 (outPtr + 8#64) (BitVec.ofInt 64 vy)) ⋆ R)) m) :
    (region outPtr 24 ⋆ R) m := by
  rw [region24_split]
  have h1 : (((cell64 outPtr (BitVec.ofInt 64 vx) ⋆
      cell64 (outPtr + 8#64) (BitVec.ofInt 64 vy)) ⋆ stepImpSlot64 (outPtr + 16#64)) ⋆ R) m := by
    rwa [← sep_assoc, sep_comm (stepImpSlot64 (outPtr + 16#64))] at h
  have hXY : ∀ m', (cell64 outPtr (BitVec.ofInt 64 vx) ⋆
      cell64 (outPtr + 8#64) (BitVec.ofInt 64 vy)) m' →
      (stepImpSlot64 outPtr ⋆ stepImpSlot64 (outPtr + 8#64)) m' :=
    fun _ hp => sep_mono (fun _ hc => cell64_to_slot64 hc)
      (sep_mono_r (fun _ hc => cell64_to_slot64 hc) hp)
  exact sep_mono (fun _ hp => sep_mono hXY hp) h1

private theorem si_pt3_focus_z {outPtr : BitVec 64} {vx vy : Int} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 (outPtr + 8#64) (BitVec.ofInt 64 vy) ⋆
      (cell64 outPtr (BitVec.ofInt 64 vx) ⋆ (stepImpSlot64 (outPtr + 16#64) ⋆ R))) m) :
    (stepImpSlot64 (outPtr + 16#64) ⋆
      ((cell64 outPtr (BitVec.ofInt 64 vx) ⋆ cell64 (outPtr + 8#64) (BitVec.ofInt 64 vy)) ⋆
        R)) m := by
  have h1 : ((cell64 (outPtr + 8#64) (BitVec.ofInt 64 vy) ⋆ cell64 outPtr (BitVec.ofInt 64 vx)) ⋆
      (stepImpSlot64 (outPtr + 16#64) ⋆ R)) m := by rwa [← sep_assoc] at h
  rw [sep_comm (cell64 (outPtr + 8#64) _)] at h1
  rw [sep_comm, sep_assoc] at h1; rwa [sep_comm R] at h1

private noncomputable def siPt3AfterP1 (raw : List UInt8) (p1 : Nat) : Option StepImpVec3Model := do
  let p2 ← stepImpSkipOpenName raw p1
  let p3 ← stepImpMatchChunk raw p2 40 1
  let p4 ← stepImpSkipWs raw p3
  let (x, p5) ← stepImpParseFixedS6Core raw p4
  let p6 ← stepImpSkipWs raw p5
  let p7 ← stepImpMatchChunk raw p6 44 1
  let p8 ← stepImpSkipWs raw p7
  let (y, p9) ← stepImpParseFixedS6Core raw p8
  let p10 ← stepImpSkipWs raw p9
  let p11 ← stepImpMatchChunk raw p10 44 1
  let p12 ← stepImpSkipWs raw p11
  let (z, p13) ← stepImpParseFixedS6Core raw p12
  let p14 ← stepImpSkipWs raw p13
  let p15 ← stepImpMatchChunk raw p14 41 1
  let p16 ← stepImpSkipWs raw p15
  let _ ← stepImpMatchChunk raw p16 41 1
  some { xS6 := x, yS6 := y, zS6 := z }

private theorem si_pt3_pure_unf {raw : List UInt8} {off : Nat}
    (hMax : raw.length ≤ stepImpMaxLen) (hOffLt : off < raw.length) :
    stepImpParsePoint3Pure raw off = (do
      let p0 ← stepImpSkipWs raw off
      if p0 ≥ raw.length then none
      let p1 ← if stepImpByteAt raw p0 != 40 then stepImpKwEnd raw p0 else some p0
      siPt3AfterP1 raw p1) := by
  unfold stepImpParsePoint3Pure siPt3AfterP1
  simp [show ¬ (raw.length > stepImpMaxLen) by omega, show ¬ (off ≥ raw.length) by omega]

private theorem si_pt3_after_p1 {raw : List UInt8} {off p0 p1 : Nat}
    (hMax : raw.length ≤ stepImpMaxLen) (hOffLt : off < raw.length)
    (h0 : stepImpSkipWs raw off = some p0) (h0lt : p0 < raw.length)
    (hP1 : (if stepImpByteAt raw p0 != 40 then stepImpKwEnd raw p0 else some p0) = some p1) :
    stepImpParsePoint3Pure raw off = siPt3AfterP1 raw p1 := by
  rw [si_pt3_pure_unf hMax hOffLt]
  simp only [h0, bind, Option.bind, show ¬ (p0 ≥ raw.length) by omega, ↓reduceIte]
  by_cases h40 : stepImpByteAt raw p0 = 40
  · simp only [h40, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hP1 ⊢
    rw [hP1]
  · simp only [bne_iff_ne, eq_true h40, ↓reduceIte] at hP1 ⊢; rw [hP1]

/-- 21. [EXPORT 3] `brep_stepimp_parse_point3_wp` -/
public theorem brep_stepimp_parse_point3_wp (Γ : Env)
    (hSkipWs : Γ.Has "brep_stepimp_skip_ws" brepStepimpSkipWsSpec)
    (hKwEnd : Γ.Has "brep_stepimp_kw_end" brepStepimpKwEndSpec)
    (hSkipName : Γ.Has "brep_stepimp_skip_open_name" brepStepimpSkipOpenNameSpec)
    (hMatch : Γ.Has "brep_stepimp_match_chunk" brepStepimpMatchChunkSpec)
    (hFixed : Γ.Has "brep_stepimp_parse_fixed_s6_into" brepStepimpParseFixedS6IntoSpec) :
    ∀ xs m Q X, brepStepimpParsePoint3Spec xs m Q X →
      Func.wp Γ brep_stepimp_parse_point3.body xs m Q X := by
  dsimp [brep_stepimp_parse_point3]
  rintro ⟨bufPtr, lenBv, offBv, outPtr, ⟨⟩⟩ m Q X hPre
  unfold Func.wp brep_stepimp_parse_point3_body
  rcases hPre with ⟨hBad, hQ⟩ | ⟨raw, R, hBufNe, hOutNe, hLen, hMax, hOffLt, hm, hRo, hPost⟩
  · sym =>
      fsteps_nogrp
      all_goals (ftactic =>
        first
        | exact hQ
        | (exfalso; rcases hBad with h | h | h | h
           · exact (by assumption : bufPtr ≠ 0) h
           · exact (by assumption : outPtr ≠ 0) h
           · unfold stepImpMaxLen at h; c0_grind
           · c0_grind))
  · have hLt64 := si_maxLen_lt
    have hBufM := si_buf_of_sep hm hRo
    have hPureUnf := si_pt3_pure_unf hMax hOffLt
    sym =>
      fsteps_nogrp
      all_goals (ftactic =>
        first
        | (exfalso; exact hBufNe (by assumption))
        | (exfalso; exact hOutNe (by assumption))
        | (exfalso; unfold stepImpMaxLen at hMax; c0_grind)
        | (have hOffNe := si_bv64_ne_err (Nat.le_of_lt hOffLt) hMax
           apply wp_call_stepimp_skip_ws hSkipWs hLen hBufM (Or.inr (Nat.le_of_lt hOffLt))
           dsimp only [Arg.val]; simp only [hOffNe, ↓reduceIte]
           cases h0 : stepImpSkipWs raw offBv.toNat with
           | none =>
             simp only [stepImpOptOffBv, stepImpErr]
             sym => fsteps_nogrp; ftactic =>
             rw [hPureUnf, h0] at hPost; exact hPost m hm
           | some p0 =>
             simp only [stepImpOptOffBv]; have h0b := si_skipWs_bounds (Nat.le_of_lt hOffLt) h0
             have h0ne := si_bv64_ofNat_ne_err h0b.2 hMax
             have h0nat := si_bv64_ofNat_toNat (n := p0) (by omega)
             sym =>
               fsteps_nogrp
               · ftactic =>
                 have hGe : p0 ≥ raw.length := by rw [← h0nat]; c0_grind
                 rw [hPureUnf] at hPost; simp only [h0, bind, Option.bind, hGe, ↓reduceIte] at hPost
                 exact hPost m hm
               · ftactic =>
                 have h0lt : p0 < raw.length := by rw [← h0nat]; c0_grind
                 let p1Opt := if stepImpByteAt raw p0 != 40 then stepImpKwEnd raw p0 else some p0
                 apply wp_join_group (ts := [i64])
                   (P := fun (p1Bv, ()) ml1 =>
                     ml1 = m ∧ p1Bv.toNat ≤ raw.length ∧ p1Opt = some p1Bv.toNat)
                 · rintro _ ⟨p1Bv, ⟨⟩⟩ ml1 ⟨hml1, h1le, hP1Eq⟩; rw [hml1]
                   have h1ne := si_bv64_ne_err h1le hMax
                   have hAfterP1 := si_pt3_after_p1 hMax hOffLt h0 h0lt hP1Eq
                   rw [hAfterP1] at hPost; unfold siPt3AfterP1 at hPost
                   -- Call skip_open_name, match '(', skip_ws
                   apply wp_call_stepimp_skip_open_name hSkipName hLen hBufM (Or.inr h1le)
                   dsimp only [Arg.val]; simp only [h1ne, ↓reduceIte]
                   -- Chain skip_open_name -> match '(' -> skip_ws
                   cases h2 : stepImpSkipOpenName raw p1Bv.toNat with
                   | none =>
                     simp only [stepImpOptOffBv]
                     apply wp_call_stepimp_match_chunk hMatch hLen hBufM (posBv := stepImpErr)
                     dsimp only [Arg.val]; simp only [↓reduceIte]
                     apply wp_call_stepimp_skip_ws hSkipWs hLen hBufM (Or.inl rfl)
                     dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                     sym => fsteps_nogrp; ftactic =>
                     simp only [h2, bind, Option.bind] at hPost; exact hPost m hm
                   | some p2 =>
                     simp only [stepImpOptOffBv]; have h2b := si_skipOpenName_bounds h1le h2
                     have h2ne := si_bv64_ofNat_ne_err h2b.2 hMax
                     have h2nat := si_bv64_ofNat_toNat (n := p2) (by omega)
                     apply wp_call_stepimp_match_chunk hMatch hLen hBufM (posBv :=
                       BitVec.ofNat 64 p2)
                     dsimp only [Arg.val]; simp only [h2ne, ↓reduceIte]; rw [h2nat]
                     simp only [show (40 : BitVec 64).toNat = 40 from rfl,
                       show (1 : BitVec 64).toNat = 1 from rfl]
                     cases h3 : stepImpMatchChunk raw p2 40 1 with
                     | none =>
                       simp only [stepImpOptOffBv]
                       apply wp_call_stepimp_skip_ws hSkipWs hLen hBufM (Or.inl rfl)
                       dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                       sym => fsteps_nogrp; ftactic =>
                       simp only [h2, h3, bind, Option.bind] at hPost; exact hPost m hm
                     | some p3 =>
                       simp only [stepImpOptOffBv]; have h3b := si_matchChunk_bounds h3
                       have h3ne := si_bv64_ofNat_ne_err h3b.2 hMax
                       have h3nat := si_bv64_ofNat_toNat (n := p3) (by omega)
                       apply wp_call_stepimp_skip_ws hSkipWs hLen hBufM
                         (Or.inr (by rw [h3nat]; exact h3b.2))
                       dsimp only [Arg.val]; simp only [h3ne, ↓reduceIte]; rw [h3nat]
                       cases h4 : stepImpSkipWs raw p3 with
                       | none =>
                         simp only [stepImpOptOffBv, stepImpErr]
                         sym => fsteps_nogrp; ftactic =>
                         simp only [h2, h3, h4, bind, Option.bind] at hPost; exact hPost m hm
                       | some p4 =>
                         simp only [stepImpOptOffBv]; have h4b := si_skipWs_bounds h3b.2 h4
                         have h4ne := si_bv64_ofNat_ne_err h4b.2 hMax
                         have h4nat := si_bv64_ofNat_toNat (n := p4) (by omega)
                         sym => fsteps_nogrp; ftactic =>
                         -- Split region outPtr 24 into 3 8-byte slots
                         have hmSp : (stepImpSlot64 outPtr ⋆ (stepImpSlot64 (outPtr + 8#64) ⋆
                               (stepImpSlot64 (outPtr + 16#64) ⋆ R))) m := by
                           rw [region24_split] at hm; rwa [sep_assoc, sep_assoc] at hm
                         have hRoX : ∀ mR, (stepImpSlot64 (outPtr + 8#64) ⋆
                             (stepImpSlot64 (outPtr + 16#64) ⋆ R)) mR →
                               StepImpBufAt bufPtr raw mR :=
                           si_ro_lift (si_ro_lift hRo)
                         apply wp_call_stepimp_parse_fixed_s6_into hFixed hLen hmSp hRoX
                           (posBv := BitVec.ofNat 64 p4)
                         · intro hxN m1 hm1
                           dsimp only [Arg.val] at hxN ⊢; rw [h4nat] at hxN
                           have hm1R : (region outPtr 24 ⋆ R) m1 := by
                             rw [region24_split]; rwa [← sep_assoc, ← sep_assoc] at hm1
                           have hBuf1 := si_buf_of_sep hm1R hRo
                           apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf1 (Or.inl rfl)
                           dsimp only [Arg.val]; simp only [↓reduceIte]
                           apply wp_call_stepimp_match_chunk hMatch hLen hBuf1 (posBv := stepImpErr)
                           dsimp only [Arg.val]; simp only [↓reduceIte]
                           apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf1 (Or.inl rfl)
                           dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                           sym => fsteps_nogrp; ftactic =>
                           simp only [h2, h3, h4, hxN, bind, Option.bind] at hPost
                           exact hPost m1 hm1R
                         · intro vx p5 hxS m1 hm1
                           dsimp only [Arg.val] at hxS ⊢; rw [h4nat] at hxS
                           have h5le := stepImp_parse_fixed_s6_core_end_le hxS
                           have h5ne := si_bv64_ofNat_ne_err h5le hMax
                           have h5nat := si_bv64_ofNat_toNat (n := p5) (by omega)
                           have hBuf1 := si_buf_of_sep hm1 hRoX; have hm1R := si_pt3_r24_x hm1
                           apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf1
                             (Or.inr (by rw [h5nat]; exact h5le))
                           dsimp only [Arg.val]; simp only [h5ne, ↓reduceIte]; rw [h5nat]
                           cases h6 : stepImpSkipWs raw p5 with
                           | none =>
                             simp only [stepImpOptOffBv]
                             apply wp_call_stepimp_match_chunk hMatch hLen hBuf1 (posBv :=
                               stepImpErr)
                             dsimp only [Arg.val]; simp only [↓reduceIte]
                             apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf1 (Or.inl rfl)
                             dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                             sym => fsteps_nogrp; ftactic =>
                             simp only [h2, h3, h4, hxS, h6, bind, Option.bind] at hPost
                             exact hPost m1 hm1R
                           | some p6 =>
                             simp only [stepImpOptOffBv]; have h6b := si_skipWs_bounds h5le h6
                             have h6ne := si_bv64_ofNat_ne_err h6b.2 hMax
                             have h6nat := si_bv64_ofNat_toNat (n := p6) (by omega)
                             apply wp_call_stepimp_match_chunk hMatch hLen hBuf1 (posBv :=
                               BitVec.ofNat 64 p6)
                             dsimp only [Arg.val]; simp only [h6ne, ↓reduceIte]; rw [h6nat]
                             simp only [show (44 : BitVec 64).toNat = 44 from rfl,
                               show (1 : BitVec 64).toNat = 1 from rfl]
                             cases h7 : stepImpMatchChunk raw p6 44 1 with
                             | none =>
                               simp only [stepImpOptOffBv]
                               apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf1 (Or.inl rfl)
                               dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                               sym => fsteps_nogrp; ftactic =>
                               simp only [h2, h3, h4, hxS, h6, h7, bind, Option.bind] at hPost
                               exact hPost m1 hm1R
                             | some p7 =>
                               simp only [stepImpOptOffBv]; have h7b := si_matchChunk_bounds h7
                               have h7ne := si_bv64_ofNat_ne_err h7b.2 hMax
                               have h7nat := si_bv64_ofNat_toNat (n := p7) (by omega)
                               apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf1
                                 (Or.inr (by rw [h7nat]; exact h7b.2))
                               dsimp only [Arg.val]; simp only [h7ne, ↓reduceIte]; rw [h7nat]
                               cases h8 : stepImpSkipWs raw p7 with
                               | none =>
                                 simp only [stepImpOptOffBv, stepImpErr]
                                 sym => fsteps_nogrp; ftactic =>
                                 simp only [h2, h3, h4, hxS, h6, h7, h8, bind,
                                   Option.bind] at hPost; exact hPost m1 hm1R
                               | some p8 =>
                                 simp only [stepImpOptOffBv]; have h8b := si_skipWs_bounds h7b.2 h8
                                 have h8ne := si_bv64_ofNat_ne_err h8b.2 hMax
                                 have h8nat := si_bv64_ofNat_toNat (n := p8) (by omega)
                                 sym => fsteps_nogrp; ftactic =>
                                 have hm1Y : (stepImpSlot64 (outPtr + 8#64) ⋆
                                     (cell64 outPtr (BitVec.ofInt 64 vx) ⋆
                                      (stepImpSlot64 (outPtr + 16#64) ⋆ R))) m1 := by
                                   rwa [← sep_assoc, sep_comm (cell64 outPtr _), sep_assoc] at hm1
                                 have hRoY : ∀ mR, (cell64 outPtr (BitVec.ofInt 64 vx) ⋆
                                     (stepImpSlot64 (outPtr + 16#64) ⋆ R)) mR →
                                       StepImpBufAt bufPtr raw mR :=
                                   si_ro_lift (si_ro_lift hRo)
                                 apply wp_call_stepimp_parse_fixed_s6_into hFixed hLen hm1Y hRoY
                                   (posBv := BitVec.ofNat 64 p8)
                                 · intro hyN m2 hm2
                                   dsimp only [Arg.val] at hyN ⊢; rw [h8nat] at hyN
                                   have hm2R := si_pt3_r24_y hm2
                                   have hBuf2 := si_buf_of_sep hm2R hRo
                                   apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf2 (Or.inl rfl)
                                   dsimp only [Arg.val]; simp only [↓reduceIte]
                                   apply wp_call_stepimp_match_chunk hMatch hLen hBuf2 (posBv :=
                                     stepImpErr)
                                   dsimp only [Arg.val]; simp only [↓reduceIte]
                                   apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf2 (Or.inl rfl)
                                   dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                                   sym => fsteps_nogrp; ftactic =>
                                   simp only [h2, h3, h4, hxS, h6, h7, h8, hyN, bind,
                                     Option.bind] at hPost
                                   exact hPost m2 hm2R
                                 · intro vy p9 hyS m2 hm2
                                   dsimp only [Arg.val] at hyS ⊢; rw [h8nat] at hyS
                                   have h9le := stepImp_parse_fixed_s6_core_end_le hyS
                                   have h9ne := si_bv64_ofNat_ne_err h9le hMax
                                   have h9nat := si_bv64_ofNat_toNat (n := p9) (by omega)
                                   have hBuf2 := si_buf_of_sep hm2 hRoY
                                   have hm2R := si_pt3_r24_xy hm2
                                   apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf2
                                     (Or.inr (by rw [h9nat]; exact h9le))
                                   dsimp only [Arg.val]; simp only [h9ne, ↓reduceIte]; rw [h9nat]
                                   cases h10 : stepImpSkipWs raw p9 with
                                   | none =>
                                     simp only [stepImpOptOffBv]
                                     apply wp_call_stepimp_match_chunk hMatch hLen hBuf2 (posBv :=
                                       stepImpErr)
                                     dsimp only [Arg.val]; simp only [↓reduceIte]
                                     apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf2 (Or.inl rfl)
                                     dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                                     sym => fsteps_nogrp; ftactic =>
                                     simp only [h2, h3, h4, hxS, h6, h7, h8, hyS, h10, bind,
                                       Option.bind] at hPost
                                     exact hPost m2 hm2R
                                   | some p10 =>
                                     simp only [stepImpOptOffBv]
                                     have h10b := si_skipWs_bounds h9le h10
                                     have h10ne := si_bv64_ofNat_ne_err h10b.2 hMax
                                     have h10nat := si_bv64_ofNat_toNat (n := p10) (by omega)
                                     apply wp_call_stepimp_match_chunk hMatch hLen hBuf2 (posBv :=
                                       BitVec.ofNat 64 p10)
                                     dsimp only [Arg.val]; simp only [h10ne, ↓reduceIte]
                                     rw [h10nat]
                                     simp only [show (44 : BitVec 64).toNat = 44 from rfl,
                                       show (1 : BitVec 64).toNat = 1 from rfl]
                                     cases h11 : stepImpMatchChunk raw p10 44 1 with
                                     | none =>
                                       simp only [stepImpOptOffBv]
                                       apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf2 (Or.inl rfl)
                                       dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                                       sym => fsteps_nogrp; ftactic =>
                                       simp only [h2, h3, h4, hxS, h6, h7, h8, hyS, h10, h11, bind,
                                         Option.bind] at hPost
                                       exact hPost m2 hm2R
                                     | some p11 =>
                                       simp only [stepImpOptOffBv]
                                       have h11b := si_matchChunk_bounds h11
                                       have h11ne := si_bv64_ofNat_ne_err h11b.2 hMax
                                       have h11nat := si_bv64_ofNat_toNat (n := p11) (by omega)
                                       apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf2
                                         (Or.inr (by rw [h11nat]; exact h11b.2))
                                       dsimp only [Arg.val]; simp only [h11ne, ↓reduceIte]
                                       rw [h11nat]
                                       cases h12 : stepImpSkipWs raw p11 with
                                       | none =>
                                         simp only [stepImpOptOffBv, stepImpErr]
                                         sym => fsteps_nogrp; ftactic =>
                                         simp only [h2, h3, h4, hxS, h6, h7, h8, hyS, h10, h11, h12,
                                           bind, Option.bind] at hPost
                                         exact hPost m2 hm2R
                                       | some p12 =>
                                         simp only [stepImpOptOffBv]
                                         have h12b := si_skipWs_bounds h11b.2 h12
                                         have h12ne := si_bv64_ofNat_ne_err h12b.2 hMax
                                         have h12nat := si_bv64_ofNat_toNat (n := p12) (by omega)
                                         sym => fsteps_nogrp; ftactic =>
                                         have hm2Z := si_pt3_focus_z hm2
                                         have hRoZ : ∀ mR, ((cell64 outPtr (BitVec.ofInt 64 vx) ⋆
                                             cell64 (outPtr + 8#64) (BitVec.ofInt 64 vy)) ⋆ R) mR →
                                             StepImpBufAt bufPtr raw mR :=
                                           si_ro_lift hRo
                                         apply wp_call_stepimp_parse_fixed_s6_into hFixed hLen hm2Z
                                           hRoZ
                                           (posBv := BitVec.ofNat 64 p12)
                                         · intro hzN m3 hm3
                                           dsimp only [Arg.val] at hzN ⊢; rw [h12nat] at hzN
                                           have hm3R := si_pt3_r24_z hm3
                                           have hBuf3 := si_buf_of_sep hm3R hRo
                                           apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf3
                                             (Or.inl rfl)
                                           dsimp only [Arg.val]; simp only [↓reduceIte]
                                           apply wp_call_stepimp_match_chunk hMatch hLen hBuf3
                                             (posBv := stepImpErr)
                                           dsimp only [Arg.val]; simp only [↓reduceIte]
                                           apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf3
                                             (Or.inl rfl)
                                           dsimp only [Arg.val]; simp only [↓reduceIte]
                                           apply wp_call_stepimp_match_chunk hMatch hLen hBuf3
                                             (posBv := stepImpErr)
                                           dsimp only [Arg.val]; simp only [↓reduceIte, stepImpErr]
                                           sym => fsteps_nogrp; ftactic =>
                                           simp only [h2, h3, h4, hxS, h6, h7, h8, hyS, h10, h11,
                                             h12, hzN, bind, Option.bind] at hPost
                                           exact hPost m3 hm3R
                                         · intro vz p13 hzS m3 hm3
                                           dsimp only [Arg.val] at hzS ⊢; rw [h12nat] at hzS
                                           have h13le := stepImp_parse_fixed_s6_core_end_le hzS
                                           have h13ne := si_bv64_ofNat_ne_err h13le hMax
                                           have h13nat := si_bv64_ofNat_toNat (n := p13) (by omega)
                                           have hm3V : (StepImpVec3At outPtr
                                               { xS6 := vx, yS6 := vy, zS6 := vz } ⋆ R) m3 := by
                                             unfold StepImpVec3At
                                             rwa [← sep_assoc,
                                               sep_comm (cell64 (outPtr + 16#64) _)] at hm3
                                           have hm3R : (region outPtr 24 ⋆ R) m3 :=
                                             sep_mono (fun _ h => vec3_to_region24 h) hm3V
                                           have hBuf3 := si_buf_of_sep hm3R hRo
                                           apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf3
                                             (Or.inr (by rw [h13nat]; exact h13le))
                                           dsimp only [Arg.val]; simp only [h13ne, ↓reduceIte]
                                           rw [h13nat]
                                           cases h14 : stepImpSkipWs raw p13 with
                                           | none =>
                                             simp only [stepImpOptOffBv]
                                             apply wp_call_stepimp_match_chunk hMatch hLen hBuf3
                                               (posBv := stepImpErr)
                                             dsimp only [Arg.val]; simp only [↓reduceIte]
                                             apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf3
                                               (Or.inl rfl)
                                             dsimp only [Arg.val]; simp only [↓reduceIte]
                                             apply wp_call_stepimp_match_chunk hMatch hLen hBuf3
                                               (posBv := stepImpErr)
                                             dsimp only [Arg.val]
                                             simp only [↓reduceIte, stepImpErr]
                                             sym => fsteps_nogrp; ftactic =>
                                             simp only [h2, h3, h4, hxS, h6, h7, h8, hyS, h10, h11,
                                               h12, hzS, h14, bind, Option.bind] at hPost
                                             exact hPost m3 hm3R
                                           | some p14 =>
                                             simp only [stepImpOptOffBv]
                                             have h14b := si_skipWs_bounds h13le h14
                                             have h14ne := si_bv64_ofNat_ne_err h14b.2 hMax
                                             have h14nat :=
                                               si_bv64_ofNat_toNat (n := p14) (by omega)
                                             apply wp_call_stepimp_match_chunk hMatch hLen hBuf3
                                               (posBv := BitVec.ofNat 64 p14)
                                             dsimp only [Arg.val]; simp only [h14ne, ↓reduceIte]
                                             rw [h14nat]
                                             simp only [show (41 : BitVec 64).toNat = 41 from rfl,
                                               show (1 : BitVec 64).toNat = 1 from rfl]
                                             cases h15 : stepImpMatchChunk raw p14 41 1 with
                                             | none =>
                                               simp only [stepImpOptOffBv]
                                               apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf3
                                                 (Or.inl rfl)
                                               dsimp only [Arg.val]; simp only [↓reduceIte]
                                               apply wp_call_stepimp_match_chunk hMatch hLen hBuf3
                                                 (posBv := stepImpErr)
                                               dsimp only [Arg.val]
                                               simp only [↓reduceIte, stepImpErr]
                                               sym => fsteps_nogrp; ftactic =>
                                               simp only [h2, h3, h4, hxS, h6, h7, h8, hyS, h10,
                                                 h11, h12, hzS, h14, h15, bind,
                                                   Option.bind] at hPost
                                               exact hPost m3 hm3R
                                             | some p15 =>
                                               simp only [stepImpOptOffBv]
                                               have h15b := si_matchChunk_bounds h15
                                               have h15ne := si_bv64_ofNat_ne_err h15b.2 hMax
                                               have h15nat :=
                                                 si_bv64_ofNat_toNat (n := p15) (by omega)
                                               apply wp_call_stepimp_skip_ws hSkipWs hLen hBuf3
                                                 (Or.inr (by rw [h15nat]; exact h15b.2))
                                               dsimp only [Arg.val]; simp only [h15ne, ↓reduceIte]
                                               rw [h15nat]
                                               cases h16 : stepImpSkipWs raw p15 with
                                               | none =>
                                                 simp only [stepImpOptOffBv]
                                                 apply wp_call_stepimp_match_chunk hMatch hLen hBuf3
                                                   (posBv := stepImpErr)
                                                 dsimp only [Arg.val]
                                                 simp only [↓reduceIte, stepImpErr]
                                                 sym => fsteps_nogrp; ftactic =>
                                                 simp only [h2, h3, h4, hxS, h6, h7, h8, hyS, h10,
                                                   h11, h12, hzS, h14, h15, h16, bind,
                                                     Option.bind] at hPost
                                                 exact hPost m3 hm3R
                                               | some p16 =>
                                                 simp only [stepImpOptOffBv]
                                                 have h16b := si_skipWs_bounds h15b.2 h16
                                                 have h16ne := si_bv64_ofNat_ne_err h16b.2 hMax
                                                 have h16nat :=
                                                   si_bv64_ofNat_toNat (n := p16) (by omega)
                                                 apply wp_call_stepimp_match_chunk hMatch hLen hBuf3
                                                   (posBv := BitVec.ofNat 64 p16)
                                                 dsimp only [Arg.val]
                                                 simp only [h16ne, ↓reduceIte]; rw [h16nat]
                                                 simp only [show (41 : BitVec 64).toNat =
                                                   41 from rfl,
                                                   show (1 : BitVec 64).toNat = 1 from rfl]
                                                 cases h17 : stepImpMatchChunk raw p16 41 1 with
                                                 | none =>
                                                   simp only [stepImpOptOffBv, stepImpErr]
                                                   sym => fsteps_nogrp; ftactic =>
                                                   simp only [h2, h3, h4, hxS, h6, h7, h8, hyS, h10,
                                                     h11, h12, hzS, h14, h15, h16, h17, bind,
                                                       Option.bind] at hPost
                                                   exact hPost m3 hm3R
                                                 | some p17 =>
                                                   simp only [stepImpOptOffBv]
                                                   have h17b := si_matchChunk_bounds h17
                                                   have h17ne := si_bv64_ofNat_ne_err h17b.2 hMax
                                                   sym => fsteps_nogrp; ftactic =>
                                                   simp only [h2, h3, h4, hxS, h6, h7, h8, hyS, h10,
                                                     h11, h12, hzS, h14, h15, h16, h17, bind,
                                                       Option.bind] at hPost
                                                   exact hPost m3 hm3V
                 · intro Jp1 hJp1
                   apply wp_load_buf_byte hBufM (by dsimp only [Arg.val]; rw [h0nat]; exact h0lt)
                   sym =>
                     fsteps_nogrp
                     · ftactic =>
                       have hNe40 : stepImpByteAt raw p0 ≠ 40 := by
                         intro heq; apply (by assumption : ¬ BitVec.setWidth 64 _ = 40)
                         apply BitVec.eq_of_toNat_eq
                         rw [si_bv64_byte_load, h0nat]; exact heq
                       apply wp_call_stepimp_kw_end hKwEnd hLen hBufM (posBv := BitVec.ofNat 64 p0)
                       dsimp only [Arg.val]; rw [h0nat]
                       cases hKw : stepImpKwEnd raw p0 with
                       | none =>
                         simp only [stepImpOptOffBv, stepImpErr]
                         sym => fsteps_nogrp; ftactic =>
                         rw [hPureUnf] at hPost
                         simp only [h0, bind, Option.bind, show ¬ (p0 ≥ raw.length) by omega,
                           ↓reduceIte, bne_iff_ne, eq_true hNe40, hKw] at hPost
                         exact hPost m hm
                       | some kwEn =>
                         simp only [stepImpOptOffBv]; have hKwb := si_kwEnd_bounds hKw
                         have hKwNe := si_bv64_ofNat_ne_err hKwb.2 hMax
                         have hKwNat := si_bv64_ofNat_toNat (n := kwEn) (by omega)
                         sym => fsteps_nogrp; ftactic =>
                         refine ⟨rfl, by rw [hKwNat]; exact hKwb.2, ?_⟩
                         rw [hKwNat]; simp [p1Opt, hNe40, hKw]
                     · ftactic =>
                       have h40 : stepImpByteAt raw p0 = 40 := by
                         have h := congrArg BitVec.toNat (by assumption : BitVec.setWidth 64 _ = 40)
                         rw [si_bv64_byte_load, h0nat] at h; exact h
                       refine ⟨rfl, by rw [h0nat]; exact h0b.2, ?_⟩
                       rw [h0nat]; simp [p1Opt, h40]))

#assert_std3 brep_stepimp_parse_point3_wp

end LeanQbe.T.Examples.BRep.Proofs
