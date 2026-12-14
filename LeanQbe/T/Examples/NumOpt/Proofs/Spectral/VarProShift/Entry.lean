/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Specs
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Helpers
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.EntryHelpers
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.EntrySlices
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Weights
import LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.ApplyVec
import LeanQbe.T.Examples.NumOpt.Proofs.Convex.CheckerHelpers
import LeanQbe.T.Examples.NumOpt.Interval.Iv64
import LeanQbe.T.Examples.NumOpt.Proofs.Tactics
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.GrindCheckers.Common.ProofPrelude
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.NumOpt.Proofs.Tactics

/-!
# `NumOpt.Proofs.Spectral.VarProShift.Entry`: `bwen_varpro_shift_apply_bytes` & `ModuleOk`

Verifies the top-level exported `SHF1` applier (`bwen_varpro_shift_apply_bytes`) via `8` compact
`c0_subexpr_slice!` proofs and packages the closed `21`-function module correctness theorem
`bwenVarProShiftModule_ok` (`18` `iv64.h` + `3` `bwen_varpro_shift_apply.h` functions, `<= std3`,
zero `sorry`, zero `maxHeartbeats` overrides).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true
set_option framecalc.normIdx true

namespace LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Entry

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext FC.Head LeanQbe.T.Frontend.C0
open LeanQbe.T.Examples.NumOpt.Spec
open LeanQbe.T.Examples.NumOpt.Spec.Spectral.VarProShift
open LeanQbe.T.Examples.NumOpt.Src.Spectral.VarProShift
open LeanQbe.T.Examples.NumOpt.Proofs
open LeanQbe.T.Examples.NumOpt.Proofs.Iv64
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerSpecs
open LeanQbe.T.Examples.NumOpt.Proofs.CheckerHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Specs
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Helpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.EntryHelpers
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.EntrySlices
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Weights
open LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.ApplyVec
open LeanQbe.T.Examples.GrindCheckers.Common
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind

private theorem vpSplit_eq (p0 p1 p2 p3 p4 p5 : Val i64) :
    bwen_varpro_shift_apply_bytes_body Val Cont (p0, p1, p2, p3, p4, p5, ()) =
      vpEntrySlice p0 p1 p2 p3 p4 p5 (vpErrBuf p4 p5)
        (vpS1Slice p0 (vpErrProb1 p4 p5) (fun n p ng =>
          vpS2Slice p0 p1 n p ng (vpErrProb2 p4 p5) (fun np =>
            vpS3Slice p2 (vpErrShf p4 p5) (fun mode dHat =>
              vpS4Slice p0 p4 np (vpErrProbX p4 p5) (fun outBwn1 =>
                vpS5Slice p0 n p np (vpErrProbReg p4 p5) (fun offLp =>
                  vpS6Slice p0 p ng offLp (vpErrProbG0 p4 p5) (vpErrProbG1 p4 p5)
                    (vpS7Slice p0 p1 outBwn1 offLp
                      (vpS8 p0 p1 p4 p5 n p np mode dHat outBwn1)))))))) :=
  rfl

/-! ## 1. Error-Exit Block Lemmas -/

private theorem ret0_of_hdr_body {probPtr shfPtr workPtr : BitVec 64}
    {pb sb wb : List UInt8} {hdrWs' outWs' : List (BitVec 64)} {R : Mem 64 → Prop} {m' : Mem 64}
    {Q : Post [i64]}
    (hfit : 64 + pb.length ≤ wb.length) (hhdrL : hdrWs'.length = 8)
    (houtL : outWs'.length * 8 = pb.length) (hwb60 : wb.length < 2 ^ 60)
    (hm' : (bytes probPtr pb ⋆ bytes shfPtr sb ⋆ array64 workPtr hdrWs' ⋆
      array64 (workPtr + 64#64) outWs' ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m')
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes shfPtr sb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenVarProShiftWitness pb sb wb') → Q (rc, ()) m') :
    Q (0#64, ()) m' := by
  obtain ⟨hlen', _, _, hjoin⟩ :=
    work_rejoin_hdr_body (workPtr := workPtr) (wb := wb) hfit hhdrL houtL hwb60
  refine hQ 0#64 _ m' hlen' (Or.inl rfl) ?_ (fun h => absurd h (by decide))
  rw [← hjoin]; exact sep_cast hm' (by fperm)

private theorem wp_err_buf {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr shfPtr workPtr wlen : BitVec 64}
    {pb sb wb : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hwl : wlen.toNat = wb.length) (hwb60 : wb.length < 2 ^ 60)
    (hm : (bytes probPtr pb ⋆ bytes shfPtr sb ⋆ bytes workPtr wb ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes shfPtr sb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenVarProShiftWitness pb sb wb') → Q (rc, ()) m') :
    wp Γ Q X (vpErrBuf workPtr wlen) m := by
  by_cases hok : workPtr ≠ 0#64 ∧ 64 ≤ wb.length ∧ (workPtr &&& 7#64) = 0#64
  · obtain ⟨hwNe, hw64, hwAl⟩ := hok
    obtain ⟨hdrWs, hhdrL, _, hsp⟩ := work_split_hdr_only hw64 hwb60 (workPtr := workPtr)
    rw [hsp, array64_hdr8_split hhdrL] at hm
    unfold vpErrBuf
    sym =>
      fsteps
      all_goals tactic =>
        first
        | exact absurd (by assumption : workPtr = 0) hwNe
        | (have hlt : wlen.toNat < (64 : BitVec 64).toNat := by assumption
           rw [show (64 : BitVec 64).toNat = 64 from rfl] at hlt; omega)
        | exact absurd hwAl (by assumption)
        | (rename_i m' hm'
           obtain ⟨hlen', hjoin⟩ := work_rejoin_hdr_only hw64 (hdrWs' :=
             [0#64, 0x7FF0000000000000#64, 0x7FF0000000000000#64, 0x7FF0000000000000#64,
              1#64, 0#64, 0#64, 0#64]) rfl hwb60 (workPtr := workPtr)
           refine hQ 0#64 _ m' hlen' (Or.inl rfl) ?_ (fun h => absurd h (by decide))
           rw [← hjoin, ← array64_hdr8_join]
           exact sep_cast hm' (by fperm))
  · unfold vpErrBuf
    sym =>
      fsteps
      all_goals tactic =>
        first
        | (have h1 : workPtr ≠ 0 := by assumption
           have h2 : ¬ wlen.toNat < (64 : BitVec 64).toNat := by assumption
           have h3 : (workPtr &&& 7#64) = 0#64 := by assumption
           rw [show (64 : BitVec 64).toNat = 64 from rfl] at h2
           exact absurd ⟨h1, by omega, h3⟩ hok)
        | exact hQ 0#64 wb m rfl (Or.inl rfl) (by assumption) (fun h => absurd h (by decide))

private theorem wp_err_prob {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr shfPtr workPtr wlen : BitVec 64}
    {pb sb wb : List UInt8} {hdrWs outWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hworkNe : workPtr ≠ 0#64) (hworkAl : (workPtr &&& 7#64) = 0#64)
    (hwl : wlen.toNat = wb.length) (hfit : 64 + pb.length ≤ wb.length)
    (hhdrL : hdrWs.length = 8) (houtL : outWs.length * 8 = pb.length)
    (hwb60 : wb.length < 2 ^ 60)
    (hm : (array64 workPtr hdrWs ⋆ bytes probPtr pb ⋆ bytes shfPtr sb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes shfPtr sb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenVarProShiftWitness pb sb wb') → Q (rc, ()) m') :
    wp Γ Q X (vpErrProb1 workPtr wlen) m := by
  rw [array64_hdr8_split hhdrL] at hm
  unfold vpErrProb1
  sym =>
    fsteps
    all_goals tactic =>
      first
      | exact absurd (by assumption : workPtr = 0) hworkNe
      | (have hlt : wlen.toNat < (64 : BitVec 64).toNat := by assumption
         rw [show (64 : BitVec 64).toNat = 64 from rfl] at hlt; omega)
      | exact absurd hworkAl (by assumption)
      | (rename_i m' hm'
         have hmJ : (bytes probPtr pb ⋆ bytes shfPtr sb ⋆
             array64 workPtr [0#64, 0x7FF0000000000000#64, 0x7FF0000000000000#64,
               0x7FF0000000000000#64, 2#64, 0#64, 0#64, 0#64] ⋆
             array64 (workPtr + 64#64) outWs ⋆
             bytes (workPtr + BitVec.ofNat 64 (64 + pb.length))
               (wb.drop (64 + pb.length)) ⋆ R) m' := by
           rw [← array64_hdr8_join]; exact sep_cast hm' (by fperm)
         exact ret0_of_hdr_body hfit rfl houtL hwb60 hmJ hQ)

private theorem wp_err_shf {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr shfPtr workPtr wlen : BitVec 64}
    {pb sb wb : List UInt8} {hdrWs outWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hworkNe : workPtr ≠ 0#64) (hworkAl : (workPtr &&& 7#64) = 0#64)
    (hwl : wlen.toNat = wb.length) (hfit : 64 + pb.length ≤ wb.length)
    (hhdrL : hdrWs.length = 8) (houtL : outWs.length * 8 = pb.length)
    (hwb60 : wb.length < 2 ^ 60)
    (hm : (array64 workPtr hdrWs ⋆ bytes probPtr pb ⋆ bytes shfPtr sb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes shfPtr sb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenVarProShiftWitness pb sb wb') → Q (rc, ()) m') :
    wp Γ Q X (vpErrShf workPtr wlen) m := by
  rw [array64_hdr8_split hhdrL] at hm
  unfold vpErrShf
  sym =>
    fsteps
    all_goals tactic =>
      first
      | exact absurd (by assumption : workPtr = 0) hworkNe
      | (have hlt : wlen.toNat < (64 : BitVec 64).toNat := by assumption
         rw [show (64 : BitVec 64).toNat = 64 from rfl] at hlt; omega)
      | exact absurd hworkAl (by assumption)
      | (rename_i m' hm'
         have hmJ : (bytes probPtr pb ⋆ bytes shfPtr sb ⋆
             array64 workPtr [0#64, 0x7FF0000000000000#64, 0x7FF0000000000000#64,
               0x7FF0000000000000#64, 3#64, 0#64, 0#64, 0#64] ⋆
             array64 (workPtr + 64#64) outWs ⋆
             bytes (workPtr + BitVec.ofNat 64 (64 + pb.length))
               (wb.drop (64 + pb.length)) ⋆ R) m' := by
           rw [← array64_hdr8_join]; exact sep_cast hm' (by fperm)
         exact ret0_of_hdr_body hfit rfl houtL hwb60 hmJ hQ)

private theorem wp_err_nonfin {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr shfPtr workPtr wlen : BitVec 64}
    {pb sb wb : List UInt8} {hdrWs outWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hworkNe : workPtr ≠ 0#64) (hworkAl : (workPtr &&& 7#64) = 0#64)
    (hwl : wlen.toNat = wb.length) (hfit : 64 + pb.length ≤ wb.length)
    (hhdrL : hdrWs.length = 8) (houtL : outWs.length * 8 = pb.length)
    (hwb60 : wb.length < 2 ^ 60)
    (hm : (array64 workPtr hdrWs ⋆ bytes probPtr pb ⋆ bytes shfPtr sb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes shfPtr sb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenVarProShiftWitness pb sb wb') → Q (rc, ()) m') :
    wp Γ Q X (vpErrNonfin workPtr wlen) m := by
  rw [array64_hdr8_split hhdrL] at hm
  unfold vpErrNonfin
  sym =>
    fsteps
    all_goals tactic =>
      first
      | exact absurd (by assumption : workPtr = 0) hworkNe
      | (have hlt : wlen.toNat < (64 : BitVec 64).toNat := by assumption
         rw [show (64 : BitVec 64).toNat = 64 from rfl] at hlt; omega)
      | exact absurd hworkAl (by assumption)
      | (rename_i m' hm'
         have hmJ : (bytes probPtr pb ⋆ bytes shfPtr sb ⋆
             array64 workPtr [0#64, 0x7FF0000000000000#64, 0x7FF0000000000000#64,
               0x7FF0000000000000#64, 4#64, 0#64, 0#64, 0#64] ⋆
             array64 (workPtr + 64#64) outWs ⋆
             bytes (workPtr + BitVec.ofNat 64 (64 + pb.length))
               (wb.drop (64 + pb.length)) ⋆ R) m' := by
           rw [← array64_hdr8_join]; exact sep_cast hm' (by fperm)
         exact ret0_of_hdr_body hfit rfl houtL hwb60 hmJ hQ)

/-! ## 2. Slice WP Proofs (`vpEntrySlice` .. `vpS7Slice` + `vpS8`) -/

private theorem vp_entry_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen shfPtr slen workPtr wlen : BitVec 64}
    {pb sb wb : List UInt8} {m : Mem 64} {kErr kNext : Expr Val Cont [i64]}
    (hpl : plen.toNat = pb.length) (hsl : slen.toNat = sb.length) (hwl : wlen.toNat = wb.length)
    (hErr : wp Γ Q X kErr m)
    (hNext : workPtr ≠ 0#64 → (workPtr &&& 7#64) = 0#64 →
      pb.length % 8 = 0 → 64 ≤ pb.length → sb.length = 32 → 64 + pb.length ≤ wb.length →
      wp Γ Q X kNext m) :
    wp Γ Q X (vpEntrySlice probPtr plen shfPtr slen workPtr wlen kErr kNext) m := by
  unfold vpEntrySlice
  sym =>
    fjoin (fun _ mE => mE = m)
    · tactic => rename_i mE hE; subst hE; exact hErr
    · fsteps_nogrp
      all_goals tactic =>
        first
        | rfl
        | (have hworkNe : workPtr ≠ 0#64 := by assumption
           have hallAl : (((probPtr ||| shfPtr) ||| workPtr) &&& 7#64) = 0#64 := by assumption
           have hworkAl : (workPtr &&& 7#64) = 0#64 := bv64_or_and7_zero_right hallAl
           have hplenMod : pb.length % 8 = 0 := by
             rw [← hpl]; exact mod8_of_and7_eq_zero (by assumption)
           have hpb64 : 64 ≤ pb.length := by
             have h : ¬ plen.toNat < (64 : BitVec 64).toNat := by assumption
             rw [show (64 : BitVec 64).toNat = 64 from rfl, hpl] at h; omega
           have hsb32 : sb.length = 32 := by
             have h : slen = 32#64 := by assumption
             rw [← hsl, h]; rfl
           have hwb64 : 64 ≤ wb.length := by
             have h : ¬ wlen.toNat < (64 : BitVec 64).toNat := by assumption
             rw [show (64 : BitVec 64).toNat = 64 from rfl, hwl] at h; omega
           have hfit : 64 + pb.length ≤ wb.length := by
             have h : plen.toNat ≤ wlen.toNat - 64 := by assumption
             rw [hpl, hwl] at h; omega
           exact hNext hworkNe hworkAl hplenMod hpb64 hsb32 hfit)

private theorem vp_list_take8_eq (ws : List (BitVec 64)) (h : 8 ≤ ws.length) :
    ws.take 8 = [ws.getD 0 0#64, ws.getD 1 0#64, ws.getD 2 0#64, ws.getD 3 0#64,
                 ws.getD 4 0#64, ws.getD 5 0#64, ws.getD 6 0#64, ws.getD 7 0#64] := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5,
    _ | ⟨w6, _ | ⟨w7, _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp_all

private theorem vp_s1_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr : BitVec 64} {pws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {kErr : Expr Val Cont [i64]}
    {kNext : Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hp8 : 8 ≤ pws.length) (hm : (array64 probPtr pws ⋆ R) m)
    (hErr : wp Γ Q X kErr m)
    (hNext : ∀ (nBV pBV ngBV : BitVec 64),
      2 ≤ nBV.toNat → nBV.toNat ≤ bwenMaxDim →
      1 ≤ pBV.toNat → pBV.toNat ≤ bwenMaxDim → ngBV.toNat ≤ pBV.toNat →
      pws.getD 0 0#64 = bwenWireMagic → pws.getD 1 0#64 = bwenWireVersion →
      pws.getD 2 0#64 = nBV → pws.getD 3 0#64 = pBV → pws.getD 4 0#64 = ngBV →
      pws.getD 5 0#64 = 0#64 →
      wp Γ Q X (kNext nBV pBV ngBV) m) :
    wp Γ Q X (vpS1Slice probPtr kErr kNext) m := by
  have hmH : (cell64 probPtr (pws.getD 0 0#64) ⋆ cell64 (probPtr + 8#64) (pws.getD 1 0#64) ⋆
      cell64 (probPtr + 16#64) (pws.getD 2 0#64) ⋆ cell64 (probPtr + 24#64) (pws.getD 3 0#64) ⋆
      cell64 (probPtr + 32#64) (pws.getD 4 0#64) ⋆ cell64 (probPtr + 40#64) (pws.getD 5 0#64) ⋆
      cell64 (probPtr + 48#64) (pws.getD 6 0#64) ⋆ cell64 (probPtr + 56#64) (pws.getD 7 0#64) ⋆
      (array64 (probPtr + 64#64) (pws.drop 8) ⋆ R)) m := by
    rw [array64_split_at' probPtr pws 8 hp8, vp_list_take8_eq pws hp8,
      array64_hdr8_split rfl] at hm
    exact sep_cast hm (by fperm)
  clear hm
  unfold vpS1Slice
  sym =>
    fsteps_nogrp
    fjoin (fun _ mE => mE = m)
    · tactic => rename_i mE hE; subst hE; exact hErr
    · fsteps_nogrp
      all_goals tactic =>
        first
        | rfl
        | (have hmag : pws.getD 0 0#64 = bwenWireMagic := by assumption
           have hver : pws.getD 1 0#64 = bwenWireVersion := by assumption
           have hfl : pws.getD 5 0#64 = 0#64 := by assumption
           have hn2 : 2 ≤ (pws.getD 2 0#64).toNat := by
             have h : ¬(pws.getD 2 0#64).toNat < (2 : BitVec 64).toNat := by assumption
             rw [show (2 : BitVec 64).toNat = 2 from rfl] at h; omega
           have hnM : (pws.getD 2 0#64).toNat ≤ bwenMaxDim := by
             have h : ¬(1048576 : BitVec 64).toNat < (pws.getD 2 0#64).toNat := by assumption
             rw [show (1048576 : BitVec 64).toNat = 1048576 from rfl] at h; unfold bwenMaxDim; omega
           have hp1 : 1 ≤ (pws.getD 3 0#64).toNat := by
             have hne : pws.getD 3 0#64 ≠ 0#64 := by assumption
             have : (pws.getD 3 0#64).toNat ≠ 0 := fun hz => hne (BitVec.eq_of_toNat_eq hz)
             omega
           have hpM : (pws.getD 3 0#64).toNat ≤ bwenMaxDim := by
             have h : ¬(1048576 : BitVec 64).toNat < (pws.getD 3 0#64).toNat := by assumption
             rw [show (1048576 : BitVec 64).toNat = 1048576 from rfl] at h; unfold bwenMaxDim; omega
           have hng : (pws.getD 4 0#64).toNat ≤ (pws.getD 3 0#64).toNat := by
             have h : ¬(pws.getD 3 0#64).toNat < (pws.getD 4 0#64).toNat := by assumption
             omega
           exact hNext _ _ _ hn2 hnM hp1 hpM hng hmag hver rfl rfl rfl hfl)

private theorem vp_s2_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen nBV pBV ngBV : BitVec 64} {pws : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} {kErr : Expr Val Cont [i64]} {kNext : Val i64 → Expr Val Cont [i64]}
    (hn2 : 2 ≤ nBV.toNat) (hnM : nBV.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ pBV.toNat) (hpM : pBV.toNat ≤ bwenMaxDim) (hng : ngBV.toNat ≤ pBV.toNat)
    (hp8 : 8 ≤ pws.length) (hplen : plen.toNat = pws.length * 8)
    (hm : (array64 probPtr pws ⋆ R) m)
    (hErr : wp Γ Q X kErr m)
    (hNext : ∀ (npBV : BitVec 64),
      npBV.toNat = nBV.toNat * pBV.toNat →
      pws.length * 8 = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat →
      (pws.getD 7 0#64).toNat = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat →
      wp Γ Q X (kNext npBV) m) :
    wp Γ Q X (vpS2Slice probPtr plen nBV pBV ngBV kErr kNext) m := by
  have hnp : (nBV * pBV).toNat = nBV.toNat * pBV.toNat := by
    unfold bwenMaxDim at hnM hpM
    have hmul : nBV.toNat * pBV.toNat ≤ 1048576 * 1048576 := Nat.mul_le_mul hnM hpM
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have hszEq := bwenProbBytesSize_eq_of_valid (by omega) hnM hp1 hpM hng
  have hszLt := bwenProbBytesSize_lt_2_60 nBV.toNat pBV.toNat ngBV.toNat
  have hbase : (64 + nBV * pBV * 8 + nBV * 8 + pBV * 40).toNat =
      64 + nBV.toNat * pBV.toNat * 8 + nBV.toNat * 8 + pBV.toNat * 40 := by
    unfold bwenMaxDim at hnM hpM
    have hmul : nBV.toNat * pBV.toNat ≤ 1048576 * 1048576 := Nat.mul_le_mul hnM hpM
    have hnp8 : (nBV * pBV * 8).toNat = nBV.toNat * pBV.toNat * 8 := by
      rw [BitVec.toNat_mul, hnp, show (8 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hn8 : (nBV * 8).toNat = nBV.toNat * 8 := by
      rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hp40 : (pBV * 40).toNat = pBV.toNat * 40 := by
      rw [BitVec.toNat_mul, show (40 : BitVec 64).toNat = 40 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have h1 : (64 + nBV * pBV * 8).toNat = 64 + nBV.toNat * pBV.toNat * 8 := by
      rw [BitVec.toNat_add, show (64 : BitVec 64).toNat = 64 from rfl, hnp8,
        Nat.mod_eq_of_lt (by omega)]
    have h2 : (64 + nBV * pBV * 8 + nBV * 8).toNat =
        64 + nBV.toNat * pBV.toNat * 8 + nBV.toNat * 8 := by
      rw [BitVec.toNat_add, h1, hn8, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, h2, hp40, Nat.mod_eq_of_lt (by omega)]
  have hm7 : (cell64 probPtr (pws.getD 0 0#64) ⋆ cell64 (probPtr + 8#64) (pws.getD 1 0#64) ⋆
      cell64 (probPtr + 16#64) (pws.getD 2 0#64) ⋆ cell64 (probPtr + 24#64) (pws.getD 3 0#64) ⋆
      cell64 (probPtr + 32#64) (pws.getD 4 0#64) ⋆ cell64 (probPtr + 40#64) (pws.getD 5 0#64) ⋆
      cell64 (probPtr + 48#64) (pws.getD 6 0#64) ⋆ cell64 (probPtr + 56#64) (pws.getD 7 0#64) ⋆
      (array64 (probPtr + 64#64) (pws.drop 8) ⋆ R)) m := by
    rw [array64_split_at' probPtr pws 8 hp8, vp_list_take8_eq pws hp8,
      array64_hdr8_split rfl] at hm
    exact sep_cast hm (by fperm)
  clear hm
  unfold vpS2Slice
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_same (ts := [i64])
        (fun (pexp, ()) => pexp.toNat = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat)
        (fun _ (pexp, ()) hpexpEq => by
          sym =>
            fjoin (fun _ mE => mE = m)
            · tactic => rename_i mE hE; subst hE; exact hErr
            · fsteps_nogrp
              all_goals tactic =>
                first
                | rfl
                | (have htot : pws.getD 7 0#64 = pexp := by assumption
                   have hplEq : plen = pexp := by assumption
                   exact hNext (nBV * pBV) hnp (by rw [← hplen, hplEq, hpexpEq])
                     (by rw [htot, hpexpEq])))
        (fun _ hJ => by
          sym =>
            fsteps_nogrp
            · -- ng > 0
              tactic =>
                have hngPos : 0 < ngBV.toNat := by
                  have h : (0 : BitVec 64).toNat < ngBV.toNat := by assumption
                  exact h
                unfold bwenMaxDim at hnM hpM
                have hng1 : (ngBV + (1 : BitVec 64)).toNat = ngBV.toNat + 1 :=
                  bv64_add1_toNat ngBV (by omega)
                have hng1_4 : ((ngBV + (1 : BitVec 64)) * 4).toNat = (ngBV.toNat + 1) * 4 := by
                  rw [BitVec.toNat_mul, hng1, show (4 : BitVec 64).toNat = 4 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hng_4 : (ngBV * (4 : BitVec 64)).toNat = ngBV.toNat * 4 := by
                  rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have ha1 : (((ngBV + (1 : BitVec 64)) * 4 + 7) &&& ~~~(7 : BitVec 64)).toNat =
                    bwenAlign8 ((ngBV.toNat + 1) * 4) := by
                  have h := bwenAlign8_bv_eq ((ngBV + (1 : BitVec 64)) * 4) (by rw [hng1_4]; omega)
                  rw [hng1_4] at h; exact h
                have ha2 : ((ngBV * (4 : BitVec 64) + 7) &&& ~~~(7 : BitVec 64)).toNat =
                    bwenAlign8 (ngBV.toNat * 4) := by
                  have h := bwenAlign8_bv_eq (ngBV * (4 : BitVec 64)) (by rw [hng_4]; omega)
                  rw [hng_4] at h; exact h
                have hng8 : (ngBV * (8 : BitVec 64)).toNat = ngBV.toNat * 8 := by
                  rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                rw [hszEq, ite_eq_left hngPos]
                unfold bwenWireHdrBytes
                have hmul : nBV.toNat * pBV.toNat ≤ 1048576 * 1048576 := Nat.mul_le_mul hnM hpM
                have ha1Lt : bwenAlign8 ((ngBV.toNat + 1) * 4) ≤ 4 * 1048576 + 16 := by
                  unfold bwenAlign8; omega
                have ha2Lt : bwenAlign8 (ngBV.toNat * 4) ≤ 4 * 1048576 + 16 := by
                  unfold bwenAlign8; omega
                have hs1 : ((64 + nBV * pBV * 8 + nBV * 8 + pBV * 40) +
                    (((ngBV + 1) * 4 + 7) &&& ~~~(7 : BitVec 64))).toNat =
                    64 + nBV.toNat * pBV.toNat * 8 + nBV.toNat * 8 + pBV.toNat * 40 +
                      bwenAlign8 ((ngBV.toNat + 1) * 4) := by
                  rw [BitVec.toNat_add, hbase, ha1, Nat.mod_eq_of_lt (by omega)]
                have hs2 : ((64 + nBV * pBV * 8 + nBV * 8 + pBV * 40) +
                    (((ngBV + 1) * 4 + 7) &&& ~~~(7 : BitVec 64)) +
                    ((ngBV * 4 + 7) &&& ~~~(7 : BitVec 64))).toNat =
                    64 + nBV.toNat * pBV.toNat * 8 + nBV.toNat * 8 + pBV.toNat * 40 +
                      bwenAlign8 ((ngBV.toNat + 1) * 4) + bwenAlign8 (ngBV.toNat * 4) := by
                  rw [BitVec.toNat_add, hs1, ha2, Nat.mod_eq_of_lt (by omega)]
                rw [BitVec.toNat_add, hs2, hng8, Nat.mod_eq_of_lt (by omega)]
            · -- ng == 0
              tactic =>
                have hng0 : ¬(0 < ngBV.toNat) := by
                  have h : ¬((0 : BitVec 64).toNat < ngBV.toNat) := by assumption
                  exact h
                rw [hszEq, ite_eq_right hng0]; exact hbase)

private theorem vp_s3_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {shfPtr : BitVec 64} {sws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {kErr : Expr Val Cont [i64]} {kNext : Val i64 → Val f64 → Expr Val Cont [i64]}
    (hswL : sws.length = 4) (hm : (array64 shfPtr sws ⋆ R) m)
    (hErr : wp Γ Q X kErr m)
    (hNext : ∀ (modeBV deltaHatBit deltaMaxBit : BitVec 64) (mode : ShiftMode),
      sws.getD 0 0#64 = shf1WireMagic →
      (sws.getD 1 0#64 &&& 0xFFFFFFFF#64) = shf1WireVersion →
      sws.getD 1 0#64 >>> 32#64 = modeBV →
      decodeShiftMode modeBV.toNat = some mode →
      modeBV = BitVec.ofNat 64 (shiftModeToNat mode) →
      sws.getD 2 0#64 = deltaHatBit →
      sws.getD 3 0#64 = deltaMaxBit →
      f64IsFinite deltaHatBit = true → f64IsFinite deltaMaxBit = true →
      0 ≤ f64ValRat deltaMaxBit → f64ValRat deltaMaxBit ≤ shf1MaxDelta →
      (f64ValRat deltaHatBit).abs ≤ f64ValRat deltaMaxBit →
      wp Γ Q X (kNext modeBV deltaHatBit) m) :
    wp Γ Q X (vpS3Slice shfPtr kErr kNext) m := by
  have hmS : (cell64 shfPtr (sws.getD 0 0#64) ⋆ cell64 (shfPtr + 8#64) (sws.getD 1 0#64) ⋆
      cell64 (shfPtr + 16#64) (sws.getD 2 0#64) ⋆
      cell64 (shfPtr + 24#64) (sws.getD 3 0#64) ⋆ R) m := by
    match sws, hswL with
    | [s0, s1, s2, s3], _ =>
      simp only [array64, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, sep_emp, sep_assoc] at hm ⊢
      have ha : ∀ a b : BitVec 64, shfPtr + a + b = shfPtr + (a + b) :=
        fun a b => BitVec.add_assoc shfPtr a b
      simp only [ha] at hm; exact sep_cast hm (by fperm)
  clear hm
  unfold vpS3Slice
  sym =>
    fsteps_nogrp
    fjoin (fun _ mE => mE = m)
    · tactic => rename_i mE hE; subst hE; exact hErr
    · fsteps_nogrp
      all_goals tactic =>
        first
        | rfl
        | (have hmag : sws.getD 0 0#64 = shf1WireMagic := by assumption
           have hver : (sws.getD 1 0#64 &&& 0xFFFFFFFF#64) = shf1WireVersion := by assumption
           have hmLe : (sws.getD 1 0#64 >>> 32#64).toNat ≤ 1 := by
             rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
               show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.shiftRight_eq_div_pow]
             exact (by assumption)
           obtain ⟨mode, hdecM, hnatM⟩ := decodeShiftMode_of_le_one hmLe
           have hmBV : (sws.getD 1 0#64 >>> 32#64) = BitVec.ofNat 64 (shiftModeToNat mode) := by
             apply BitVec.eq_of_toNat_eq
             rw [BitVec.toNat_ofNat, hnatM, Nat.mod_eq_of_lt (by omega)]
           have hdHatF : f64IsFinite (sws.getD 2 0#64) = true :=
             (f64IsFinite_iff_expMask _).mpr (by assumption)
           have hdMaxF : f64IsFinite (sws.getD 3 0#64) = true :=
             (f64IsFinite_iff_expMask _).mpr (by assumption)
           have hdMax0 : 0 ≤ f64ValRat (sws.getD 3 0#64) := by
             have h := (fcmpLeaf_eq_rat_ge hdMaxF f64IsFinite_zero).mp (by assumption)
             rwa [f64ValRat_zero] at h
           have hdMax4 : f64ValRat (sws.getD 3 0#64) ≤ shf1MaxDelta := by
             have h := (fcmpLeaf_eq_rat_le hdMaxF f64IsFinite_four).mp (by assumption)
             rwa [f64ValRat_four] at h
           have hdAbs : (f64ValRat (sws.getD 2 0#64)).abs ≤ f64ValRat (sws.getD 3 0#64) := by
             have habsF : f64IsFinite (sws.getD 2 0#64 &&& 0x7FFFFFFFFFFFFFFF#64) = true := by
               rw [f64IsFinite_fabs]; exact hdHatF
             have h := (fcmpLeaf_eq_rat_le habsF hdMaxF).mp (by assumption)
             rwa [f64ValRat_fabs] at h
           exact hNext _ _ _ mode hmag hver rfl hdecM hmBV rfl rfl
             hdHatF hdMaxF hdMax0 hdMax4 hdAbs)

private theorem vp_s4_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr workPtr npBV : BitVec 64} {pws outWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64}
    {kErr : Expr Val Cont [i64]} {kNext : Val i64 → Expr Val Cont [i64]}
    (hnpLt : npBV.toNat < 2 ^ 56) (hplen : 8 + npBV.toNat ≤ pws.length)
    (houtL : outWs.length = pws.length)
    (hm : (array64 probPtr pws ⋆ array64 (workPtr + 64#64) outWs ⋆ R) m)
    (hErr : ∀ (outWs' : List (BitVec 64)) (m' : Mem 64),
      outWs'.length = pws.length →
      (array64 probPtr pws ⋆ array64 (workPtr + 64#64) outWs' ⋆ R) m' → wp Γ Q X kErr m')
    (hNext : ∀ (outWs' : List (BitVec 64)) (m' : Mem 64),
      outWs'.length = pws.length →
      (array64 probPtr pws ⋆ array64 (workPtr + 64#64) outWs' ⋆ R) m' →
      (∀ k < npBV.toNat,
        f64IsFinite (pws.getD (8 + k) 0#64) = true ∧
        outWs'.getD (8 + k) 0#64 = pws.getD (8 + k) 0#64) →
      wp Γ Q X (kNext (workPtr + 64#64)) m') :
    wp Γ Q X (vpS4Slice probPtr workPtr npBV kErr kNext) m := by
  have hPsp := array64_split_at' probPtr pws 8 (by omega)
  have hPsp2 := array64_split_at' (probPtr + 64#64) (pws.drop 8) npBV.toNat (by simp; omega)
  have hOsp := array64_split_at' (workPtr + 64#64) outWs 8 (by omega)
  have hOsp2 := array64_split_at' (workPtr + 64#64 + 64#64) (outWs.drop 8) npBV.toNat
    (by simp; omega)
  have hrejoinO : ∀ (xOut : List (BitVec 64)), xOut.length = npBV.toNat →
      let out' := outWs.take 8 ++ xOut ++ outWs.drop (8 + npBV.toNat)
      out'.length = pws.length ∧
      (array64 (workPtr + 64#64) (outWs.take 8) ⋆ array64 (workPtr + 64#64 + 64#64) xOut ⋆
        array64 (workPtr + 64#64 + 64#64 + BitVec.ofNat 64 (8 * npBV.toNat))
          (outWs.drop (8 + npBV.toNat))) = array64 (workPtr + 64#64) out' := fun xOut hxL => by
    intro out'
    have hl' : out'.length = pws.length := by dsimp only [out']; simp [houtL, hxL]; omega
    refine ⟨hl', ?_⟩
    have h1 := array64_join_at (workPtr + 64#64 + 64#64) xOut (outWs.drop (8 + npBV.toNat))
    rw [hxL] at h1
    have h2 := array64_join_at (workPtr + 64#64) (outWs.take 8)
      (xOut ++ outWs.drop (8 + npBV.toNat))
    rw [List.length_take_of_le (by omega)] at h2
    dsimp only [out']; rw [List.append_assoc, ← h2, ← h1, sep_assoc]
  let xIn := (pws.drop 8).take npBV.toNat
  have hxInL : xIn.length = npBV.toNat := by dsimp only [xIn]; simp; omega
  have hmSplit : (array64 (probPtr + 64#64) xIn ⋆
      array64 (workPtr + 64#64 + 64#64) ((outWs.drop 8).take npBV.toNat) ⋆
      (array64 probPtr (pws.take 8) ⋆
       array64 (probPtr + 64#64 + BitVec.ofNat 64 (8 * npBV.toNat)) (pws.drop (8 + npBV.toNat)) ⋆
       array64 (workPtr + 64#64) (outWs.take 8) ⋆
       array64 (workPtr + 64#64 + 64#64 + BitVec.ofNat 64 (8 * npBV.toNat))
         (outWs.drop (8 + npBV.toNat)) ⋆ R)) m := by
    rw [hPsp, hPsp2, List.drop_drop, hOsp, hOsp2, List.drop_drop] at hm
    exact sep_cast hm (by fperm)
  unfold vpS4Slice
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (xk, ()) mL =>
          ∃ xOut : List (BitVec 64),
            xOut.length = npBV.toNat ∧
            (array64 (probPtr + 64#64) xIn ⋆
             array64 (workPtr + 64#64 + 64#64) xOut ⋆
             (array64 probPtr (pws.take 8) ⋆
              array64 (probPtr + 64#64 + BitVec.ofNat 64 (8 * npBV.toNat))
                (pws.drop (8 + npBV.toNat)) ⋆
              array64 (workPtr + 64#64) (outWs.take 8) ⋆
              array64 (workPtr + 64#64 + 64#64 + BitVec.ofNat 64 (8 * npBV.toNat))
                (outWs.drop (8 + npBV.toNat)) ⋆ R)) mL ∧
            xk.toNat ≤ npBV.toNat ∧
            ∀ k < xk.toNat,
              f64IsFinite (pws.getD (8 + k) 0#64) = true ∧
              xOut.getD k 0#64 = pws.getD (8 + k) 0#64)
        (fun (xk, ()) _ => npBV.toNat - xk.toNat)
        (fun _ _ => by
          sym =>
            fsteps_nogrp
            tactic =>
              exact ⟨(outWs.drop 8).take npBV.toNat, by simp [houtL]; omega, hmSplit, Nat.zero_le _,
                fun k hk => by rw [show (0 : BitVec 64).toNat = 0 from rfl] at hk; omega⟩)
        (fun _ (xk, ()) mL ⟨xOut, hxOL, hmL, hxkLe, hxkPrev⟩ ih => by
          sym =>
            fsteps_nogrp
            · -- xk < np, finite: measure decrease
              tactic =>
                have hlt : xk.toNat < npBV.toNat := by assumption
                have hx1 : (xk + (1 : BitVec 64)).toNat = xk.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                rw [hx1]; omega
            · -- xk < np, finite: invariant preserved
              tactic =>
                have hlt : xk.toNat < npBV.toNat := by assumption
                have hx1 : (xk + (1 : BitVec 64)).toNat = xk.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                have hg : xIn[xk.toNat]'(by omega) = pws.getD (8 + xk.toNat) 0#64 := by
                  dsimp only [xIn]
                  rw [List.getElem_take, List.getElem_drop, getElem_eq_getD pws 0#64 (by omega) rfl]
                have hfin : f64IsFinite (pws.getD (8 + xk.toNat) 0#64) = true := by
                  rw [← hg]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                refine ⟨xOut.set xk.toNat (xIn[xk.toNat]'(by omega)),
                  by simp [hxOL], (by framecalc), by rw [hx1]; omega, ?_⟩
                intro k hk; rw [hx1] at hk
                by_cases hkeq : k = xk.toNat
                · subst hkeq
                  rw [← getElem_eq_getD (xOut.set xk.toNat (xIn[xk.toNat]'(by omega))) 0#64
                        (by rw [List.length_set, hxOL]; omega) rfl,
                    List.getElem_set_self (by rw [List.length_set, hxOL]; omega), hg]
                  exact ⟨hfin, rfl⟩
                · rw [← getElem_eq_getD (xOut.set xk.toNat (xIn[xk.toNat]'(by omega))) 0#64
                        (by rw [List.length_set, hxOL]; omega) rfl,
                    List.getElem_set_ne (by omega) (by rw [List.length_set, hxOL]; omega),
                    getElem_eq_getD xOut 0#64 (by omega) rfl]
                  exact hxkPrev k (by omega)
            · -- xk < np, non-finite -> kErr
              tactic =>
                obtain ⟨hl', hjoinO⟩ := hrejoinO xOut hxOL
                refine hErr _ mL hl' ?_
                rw [hPsp, hPsp2, List.drop_drop, ← hjoinO]
                exact sep_cast hmL (by fperm)
            · -- xk == np -> kNext
              tactic =>
                have hge : ¬(xk.toNat < npBV.toNat) := by assumption
                have hxkEq : xk.toNat = npBV.toNat := by omega
                obtain ⟨hl', hjoinO⟩ := hrejoinO xOut hxOL
                refine hNext _ mL hl' ?_ ?_
                · rw [hPsp, hPsp2, List.drop_drop, ← hjoinO]
                  exact sep_cast hmL (by fperm)
                · intro k hk
                  obtain ⟨hf, heq⟩ := hxkPrev k (by omega)
                  have hget :
                      (outWs.take 8 ++ xOut ++ outWs.drop (8 + npBV.toNat)).getD (8 + k) 0#64 =
                      xOut.getD k 0#64 := by
                    rw [List.append_assoc, List.getD_eq_getElem?_getD,
                      List.getElem?_append_right (by simp [houtL]; omega),
                      List.length_take_of_le (by omega), Nat.add_sub_cancel_left,
                      List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
                  rw [hget, heq]; exact ⟨hf, rfl⟩)

private theorem vp_s5_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr nBV pBV npBV : BitVec 64} {pws : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    {kErr : Expr Val Cont [i64]} {kNext : Val i64 → Expr Val Cont [i64]}
    (hn2 : 2 ≤ nBV.toNat) (hnM : nBV.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ pBV.toNat) (hpM : pBV.toNat ≤ bwenMaxDim)
    (hnp : npBV.toNat = nBV.toNat * pBV.toNat)
    (hlen : 8 + npBV.toNat + nBV.toNat + 5 * pBV.toNat ≤ pws.length)
    (hm : (array64 probPtr pws ⋆ R) m)
    (hErr : wp Γ Q X kErr m)
    (hNext : ∀ (offLpBV : BitVec 64),
      offLpBV.toNat = 8 * (8 + npBV.toNat + nBV.toNat) →
      probNonnegVecOk pws pBV.toNat (8 + npBV.toNat + nBV.toNat) = true →
      probNonnegVecOk pws pBV.toNat (8 + npBV.toNat + nBV.toNat + pBV.toNat) = true →
      probNonnegVecOk pws pBV.toNat (8 + npBV.toNat + nBV.toNat + pBV.toNat + pBV.toNat) = true →
      probBoxOk pws pBV.toNat (8 + npBV.toNat + nBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat)
        (8 + npBV.toNat + nBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat) = true →
      wp Γ Q X (kNext offLpBV) m) :
    wp Γ Q X (vpS5Slice probPtr nBV pBV npBV kErr kNext) m := by
  let offLp : Nat := 8 + npBV.toNat + nBV.toNat
  have hoffBound : offLp + 5 * pBV.toNat < 2 ^ 56 := by
    unfold bwenMaxDim at hnM hpM
    have hmul : nBV.toNat * pBV.toNat ≤ 1048576 * 1048576 := Nat.mul_le_mul hnM hpM
    dsimp only [offLp]; omega
  let offLpBV : BitVec 64 := 64 + npBV * 8 + nBV * 8
  have hoffLpEq : offLpBV.toNat = 8 * offLp := by
    dsimp only [offLpBV, offLp]
    have hnp8 : (npBV * (8 : BitVec 64)).toNat = npBV.toNat * 8 := by
      rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hn8 : (nBV * (8 : BitVec 64)).toNat = nBV.toNat * 8 := by
      rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have h1 : ((64 : BitVec 64) + npBV * 8).toNat = 64 + npBV.toNat * 8 := by
      rw [BitVec.toNat_add, show (64 : BitVec 64).toNat = 64 from rfl, hnp8,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, h1, hn8, Nat.mod_eq_of_lt (by omega)]; omega
  have hp8 : (pBV * 8#64).toNat = 8 * pBV.toNat := by
    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have haddrK : ∀ k : Nat, k ≤ 5 →
      probPtr + (offLpBV + BitVec.ofNat 64 k * pBV * 8#64) =
        probPtr + BitVec.ofNat 64 (8 * (offLp + k * pBV.toNat)) := fun k hk => by
    congr 1; apply BitVec.eq_of_toNat_eq
    have hkp : (BitVec.ofNat 64 k * pBV).toNat = k * pBV.toNat := by
      have hkMod : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, hkMod]
      have hm : k * pBV.toNat ≤ 5 * bwenMaxDim := Nat.mul_le_mul hk hpM
      unfold bwenMaxDim at hm; rw [Nat.mod_eq_of_lt (by omega)]
    have hkp8 : (BitVec.ofNat 64 k * pBV * 8#64).toNat = 8 * (k * pBV.toNat) := by
      rw [BitVec.toNat_mul, hkp, show (8#64 : BitVec 64).toNat = 8 from rfl]
      have hm : k * pBV.toNat ≤ 5 * bwenMaxDim := Nat.mul_le_mul hk hpM
      unfold bwenMaxDim at hm; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [BitVec.toNat_add, hoffLpEq, hkp8, BitVec.toNat_ofNat]
    have hm : k * pBV.toNat ≤ 5 * bwenMaxDim := Nat.mul_le_mul hk hpM
    unfold bwenMaxDim at hm
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hSp0 := array64_split_at' probPtr pws offLp (by dsimp only [offLp]; omega)
  have hSp1 := array64_split_at' (probPtr + BitVec.ofNat 64 (8 * offLp)) (pws.drop offLp) pBV.toNat
    (by simp [offLp]; omega)
  have hSp2 := array64_split_at' (probPtr + BitVec.ofNat 64 (8 * (offLp + pBV.toNat)))
    (pws.drop (offLp + pBV.toNat)) pBV.toNat (by simp [offLp]; omega)
  have hSp3 := array64_split_at' (probPtr + BitVec.ofNat 64 (8 * (offLp + 2 * pBV.toNat)))
    (pws.drop (offLp + 2 * pBV.toNat)) pBV.toNat (by simp [offLp]; omega)
  have hSp4 := array64_split_at' (probPtr + BitVec.ofNat 64 (8 * (offLp + 3 * pBV.toNat)))
    (pws.drop (offLp + 3 * pBV.toNat)) pBV.toNat (by simp [offLp]; omega)
  have hSp5 := array64_split_at' (probPtr + BitVec.ofNat 64 (8 * (offLp + 4 * pBV.toNat)))
    (pws.drop (offLp + 4 * pBV.toNat)) pBV.toNat (by simp [offLp]; omega)
  have ha : ∀ a b : Nat,
      probPtr + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 (8 * b) =
        probPtr + BitVec.ofNat 64 (8 * (a + b)) := fun a b => by
    rw [BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add, Nat.mul_add]
  let wLp := (pws.drop offLp).take pBV.toNat
  let wLn := (pws.drop (offLp + pBV.toNat)).take pBV.toNat
  let wRh := (pws.drop (offLp + 2 * pBV.toNat)).take pBV.toNat
  let wLo := (pws.drop (offLp + 3 * pBV.toNat)).take pBV.toNat
  let wHi := (pws.drop (offLp + 4 * pBV.toNat)).take pBV.toNat
  have h5L : wLp.length = pBV.toNat ∧ wLn.length = pBV.toNat ∧ wRh.length = pBV.toNat ∧
      wLo.length = pBV.toNat ∧ wHi.length = pBV.toNat := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [wLp, wLn, wRh, wLo, wHi, offLp] <;> omega
  have hm5 : (array64 (probPtr + (64 + npBV * 8 + nBV * 8)) wLp ⋆
      array64 (probPtr + (64 + npBV * 8 + nBV * 8) + pBV * 8) wLn ⋆
      array64 (probPtr + (64 + npBV * 8 + nBV * 8) + 2 * pBV * 8) wRh ⋆
      array64 (probPtr + (64 + npBV * 8 + nBV * 8) + 3 * pBV * 8) wLo ⋆
      array64 (probPtr + (64 + npBV * 8 + nBV * 8) + 4 * pBV * 8) wHi ⋆
      (array64 probPtr (pws.take offLp) ⋆
       array64 (probPtr + BitVec.ofNat 64 (8 * (offLp + 5 * pBV.toNat)))
         (pws.drop (offLp + 5 * pBV.toNat)) ⋆ R)) m := by
    have h0 : probPtr + (64 + npBV * 8 + nBV * 8) = probPtr + BitVec.ofNat 64 (8 * offLp) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [hoffLpEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h1 : probPtr + (64 + npBV * 8 + nBV * 8) + pBV * 8 =
        probPtr + BitVec.ofNat 64 (8 * (offLp + pBV.toNat)) := by
      rw [BitVec.add_assoc]; have := haddrK 1 (by omega); simpa [offLpBV] using this
    have h2 : probPtr + (64 + npBV * 8 + nBV * 8) + 2 * pBV * 8 =
        probPtr + BitVec.ofNat 64 (8 * (offLp + 2 * pBV.toNat)) := by
      rw [BitVec.add_assoc]; exact haddrK 2 (by omega)
    have h3 : probPtr + (64 + npBV * 8 + nBV * 8) + 3 * pBV * 8 =
        probPtr + BitVec.ofNat 64 (8 * (offLp + 3 * pBV.toNat)) := by
      rw [BitVec.add_assoc]; exact haddrK 3 (by omega)
    have h4 : probPtr + (64 + npBV * 8 + nBV * 8) + 4 * pBV * 8 =
        probPtr + BitVec.ofNat 64 (8 * (offLp + 4 * pBV.toNat)) := by
      rw [BitVec.add_assoc]; exact haddrK 4 (by omega)
    rw [h4, h3, h2, h1, h0]
    rw [hSp0, hSp1, ha, List.drop_drop, hSp2, ha, List.drop_drop,
      show offLp + pBV.toNat + pBV.toNat = offLp + 2 * pBV.toNat by omega,
      hSp3, ha, List.drop_drop,
      show offLp + 2 * pBV.toNat + pBV.toNat = offLp + 3 * pBV.toNat by omega,
      hSp4, ha, List.drop_drop,
      show offLp + 3 * pBV.toNat + pBV.toNat = offLp + 4 * pBV.toNat by omega,
      hSp5, ha, List.drop_drop,
      show offLp + 4 * pBV.toNat + pBV.toNat = offLp + 5 * pBV.toNat by omega] at hm
    exact sep_cast hm (by fperm)
  clear hm
  unfold vpS5Slice
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i64])
        (fun (j, ()) => j.toNat ≤ pBV.toNat ∧
          ∀ k < j.toNat,
            (f64IsFinite (pws.getD (offLp + k) 0#64) = true ∧
              0 ≤ f64ValRat (pws.getD (offLp + k) 0#64)) ∧
            (f64IsFinite (pws.getD (offLp + pBV.toNat + k) 0#64) = true ∧
              0 ≤ f64ValRat (pws.getD (offLp + pBV.toNat + k) 0#64)) ∧
            (f64IsFinite (pws.getD (offLp + 2 * pBV.toNat + k) 0#64) = true ∧
              0 ≤ f64ValRat (pws.getD (offLp + 2 * pBV.toNat + k) 0#64)) ∧
            ∃ loO hiO,
              decodeLoBound (pws.getD (offLp + 3 * pBV.toNat + k) 0#64) = some loO ∧
              decodeHiBound (pws.getD (offLp + 4 * pBV.toNat + k) 0#64) = some hiO ∧
              optBoundLe loO hiO = true)
        (fun (j, ()) => pBV.toNat - j.toNat)
        (fun _ _ => by
          sym =>
            fsteps_nogrp
            tactic =>
              exact ⟨Nat.zero_le _, fun k hk => by
                rw [show (0 : BitVec 64).toNat = 0 from rfl] at hk; omega⟩)
        (fun _ (j, ()) ⟨hjLe, hjPrev⟩ ih => by
          sym =>
            fsteps_nogrp
            · -- j < p: join for error block
              ftactic =>
                have hjLt : j.toNat < pBV.toNat := by assumption
                sym =>
                  fsteps_nogrp
                  fjoin (fun _ mE => mE = m)
                  · tactic => rename_i mE hE; subst hE; exact hErr
                  · fsteps_nogrp
                    all_goals tactic =>
                      first
                      | rfl
                      | (have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
                         rw [hj1]; omega)
                      | (have hj1 := bv64_add1_toNat j (by unfold bwenMaxDim at hpM; omega)
                         have gLp : wLp[j.toNat]'(by omega) = pws.getD (offLp + j.toNat) 0#64 := by
                           dsimp only [wLp]; rw [List.getElem_take, List.getElem_drop,
                             getElem_eq_getD pws 0#64 (by dsimp only [offLp]; omega) rfl]
                         have gLn : wLn[j.toNat]'(by omega) =
                             pws.getD (offLp + pBV.toNat + j.toNat) 0#64 := by
                           dsimp only [wLn]; rw [List.getElem_take, List.getElem_drop,
                             getElem_eq_getD pws 0#64 (by dsimp only [offLp]; omega) rfl]
                         have gRh : wRh[j.toNat]'(by omega) =
                             pws.getD (offLp + 2 * pBV.toNat + j.toNat) 0#64 := by
                           dsimp only [wRh]; rw [List.getElem_take, List.getElem_drop,
                             getElem_eq_getD pws 0#64 (by dsimp only [offLp]; omega) rfl]
                         have gLo : wLo[j.toNat]'(by omega) =
                             pws.getD (offLp + 3 * pBV.toNat + j.toNat) 0#64 := by
                           dsimp only [wLo]; rw [List.getElem_take, List.getElem_drop,
                             getElem_eq_getD pws 0#64 (by dsimp only [offLp]; omega) rfl]
                         have gHi : wHi[j.toNat]'(by omega) =
                             pws.getD (offLp + 4 * pBV.toNat + j.toNat) 0#64 := by
                           dsimp only [wHi]; rw [List.getElem_take, List.getElem_drop,
                             getElem_eq_getD pws 0#64 (by dsimp only [offLp]; omega) rfl]
                         have hlpF : f64IsFinite (pws.getD (offLp + j.toNat) 0#64) = true := by
                           rw [← gLp]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                         have hlp0 : 0 ≤ f64ValRat (pws.getD (offLp + j.toNat) 0#64) := by
                           have h := (fcmpLeaf_eq_rat_ge hlpF f64IsFinite_zero).mp
                             (by rw [← gLp]; assumption)
                           rwa [f64ValRat_zero] at h
                         have hlnF : f64IsFinite
                             (pws.getD (offLp + pBV.toNat + j.toNat) 0#64) = true := by
                           rw [← gLn]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                         have hln0 :
                             0 ≤ f64ValRat (pws.getD (offLp + pBV.toNat + j.toNat) 0#64) := by
                           have h := (fcmpLeaf_eq_rat_ge hlnF f64IsFinite_zero).mp
                             (by rw [← gLn]; assumption)
                           rwa [f64ValRat_zero] at h
                         have hrhF : f64IsFinite
                             (pws.getD (offLp + 2 * pBV.toNat + j.toNat) 0#64) = true := by
                           rw [← gRh]; exact (f64IsFinite_iff_expMask _).mpr (by assumption)
                         have hrh0 :
                             0 ≤ f64ValRat (pws.getD (offLp + 2 * pBV.toNat + j.toNat) 0#64) := by
                           have h := (fcmpLeaf_eq_rat_ge hrhF f64IsFinite_zero).mp
                             (by rw [← gRh]; assumption)
                           rwa [f64ValRat_zero] at h
                         have hbox := lo_hi_decoded_of_checks
                           (lj := pws.getD (offLp + 3 * pBV.toNat + j.toNat) 0#64)
                           (hj := pws.getD (offLp + 4 * pBV.toNat + j.toNat) 0#64)
                           (by
                             rw [← gLo, BitVec.toNat_and,
                               show (9223372036854775807 : BitVec 64).toNat = 2 ^ 63 - 1 from rfl,
                               Nat.and_two_pow_sub_one_eq_mod,
                               show (9218868437227405312 : BitVec 64).toNat =
                                 9218868437227405312 from rfl]
                             have h : wLo[j.toNat].toNat % 2 ^ 63 ≤ 9218868437227405312 := by
                               assumption
                             omega)
                           (by
                             rw [← gHi, BitVec.toNat_and,
                               show (9223372036854775807 : BitVec 64).toNat = 2 ^ 63 - 1 from rfl,
                               Nat.and_two_pow_sub_one_eq_mod,
                               show (9218868437227405312 : BitVec 64).toNat =
                                 9218868437227405312 from rfl]
                             have h : wHi[j.toNat].toNat % 2 ^ 63 ≤ 9218868437227405312 := by
                               assumption
                             omega)
                           (by rw [← gLo, ← gHi]; assumption)
                           (by rw [← gLo]; assumption) (by rw [← gHi]; assumption)
                         refine ⟨by rw [hj1]; omega, fun k hk => ?_⟩
                         rw [hj1] at hk
                         by_cases hkj : k = j.toNat
                         · subst hkj; exact ⟨⟨hlpF, hlp0⟩, ⟨hlnF, hln0⟩, ⟨hrhF, hrh0⟩, hbox⟩
                         · exact hjPrev k (by omega))
            · -- j == p -> kNext
              tactic =>
                have hjP : j.toNat = pBV.toNat := by
                  have hnot : ¬(j.toNat < pBV.toNat) := by assumption
                  omega
                refine hNext offLpBV hoffLpEq
                  (probNonnegVecOk_of_all fun k => (hjPrev k.val (by omega)).1)
                  (probNonnegVecOk_of_all fun k => (hjPrev k.val (by omega)).2.1)
                  (probNonnegVecOk_of_all fun k => by
                    rw [show offLp + pBV.toNat + pBV.toNat + k.val =
                      offLp + 2 * pBV.toNat + k.val by omega]
                    exact (hjPrev k.val (by omega)).2.2.1)
                  (probBoxOk_of_all fun k => by
                    rw [show offLp + pBV.toNat + pBV.toNat + pBV.toNat + k.val =
                          offLp + 3 * pBV.toNat + k.val by omega,
                        show offLp + pBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat + k.val =
                          offLp + 4 * pBV.toNat + k.val by omega]
                    exact (hjPrev k.val (by omega)).2.2.2))

private theorem vp_s6_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr pBV ngBV offLpBV : BitVec 64} {pws : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} {offLp : Nat} {kErr0 kErr1 kNext : Expr Val Cont [i64]}
    (hp1 : 1 ≤ pBV.toNat) (hpM : pBV.toNat ≤ bwenMaxDim) (hngLe : ngBV.toNat ≤ pBV.toNat)
    (hoffLpEq : offLpBV.toNat = 8 * offLp) (hplen60 : pws.length * 8 < 2 ^ 60)
    (hLenPos : 0 < ngBV.toNat →
      offLp + 5 * pBV.toNat + bwenAlign8 ((ngBV.toNat + 1) * 4) / 8 +
        bwenAlign8 (ngBV.toNat * 4) / 8 + ngBV.toNat ≤ pws.length)
    (hm : (array64 probPtr pws ⋆ R) m)
    (hErr0 : wp Γ Q X kErr0 m) (hErr1 : wp Γ Q X kErr1 m)
    (hNext :
      probGrpOk pws pBV.toNat ngBV.toNat
        (offLp + 5 * pBV.toNat)
        (offLp + 5 * pBV.toNat + bwenAlign8 ((ngBV.toNat + 1) * 4) / 8)
        (offLp + 5 * pBV.toNat + bwenAlign8 ((ngBV.toNat + 1) * 4) / 8 +
          bwenAlign8 (ngBV.toNat * 4) / 8) = true →
      wp Γ Q X kNext m) :
    wp Γ Q X (vpS6Slice probPtr pBV ngBV offLpBV kErr0 kErr1 kNext) m := by
  let offGp := offLp + 5 * pBV.toNat
  let wGp := bwenAlign8 ((ngBV.toNat + 1) * 4) / 8
  let wGk := bwenAlign8 (ngBV.toNat * 4) / 8
  let offGk := offGp + wGp
  let offGw := offGk + wGk
  unfold vpS6Slice
  refine wp_join0_same (probGrpOk pws pBV.toNat ngBV.toNat offGp offGk offGw = true)
    (fun _ hGrpOk => hNext hGrpOk) (fun _ hJ => ?_)
  sym =>
    fsteps_nogrp
    · -- ng > 0
      ftactic =>
        have hngPos : 0 < ngBV.toNat := by assumption
        have hpLen := hLenPos hngPos
        unfold bwenMaxDim at hpM
        have hng1 : (ngBV + (1 : BitVec 64)).toNat = ngBV.toNat + 1 :=
          bv64_add1_toNat ngBV (by omega)
        have hng1_4 : ((ngBV + (1 : BitVec 64)) * 4).toNat = (ngBV.toNat + 1) * 4 := by
          rw [BitVec.toNat_mul, hng1, show (4 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hng_4 : (ngBV * (4 : BitVec 64)).toNat = ngBV.toNat * 4 := by
          rw [BitVec.toNat_mul, show (4 : BitVec 64).toNat = 4 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have haGp : (((ngBV + (1 : BitVec 64)) * 4 + 7) &&& ~~~(7 : BitVec 64)).toNat =
            8 * wGp := by
          have h1 := bwenAlign8_bv_eq ((ngBV + (1 : BitVec 64)) * 4) (by rw [hng1_4]; omega)
          rw [hng1_4] at h1
          have h2 := bwenAlign8_div8_mul8 ((ngBV.toNat + 1) * 4)
          rw [Nat.mul_comm] at h2; dsimp only [wGp]; exact h1.trans h2.symm
        have haGk : ((ngBV * (4 : BitVec 64) + 7) &&& ~~~(7 : BitVec 64)).toNat = 8 * wGk := by
          have h1 := bwenAlign8_bv_eq (ngBV * (4 : BitVec 64)) (by rw [hng_4]; omega)
          rw [hng_4] at h1
          have h2 := bwenAlign8_div8_mul8 (ngBV.toNat * 4)
          rw [Nat.mul_comm] at h2; dsimp only [wGk]; exact h1.trans h2.symm
        have h5p8 : ((5 : BitVec 64) * pBV * 8).toNat = 5 * pBV.toNat * 8 := by
          have h5p : ((5 : BitVec 64) * pBV).toNat = 5 * pBV.toNat := by
            rw [BitVec.toNat_mul, show (5 : BitVec 64).toNat = 5 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          rw [BitVec.toNat_mul, h5p, show (8 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hoffGpBV : offLpBV + 5 * pBV * 8 = BitVec.ofNat 64 (8 * offGp) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hoffLpEq, h5p8, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          dsimp only [offGp]; omega
        have hoffGkBV : (offLpBV + 5 * pBV * 8) +
            (((ngBV + 1) * 4 + 7) &&& ~~~(7 : BitVec 64)) = BitVec.ofNat 64 (8 * offGk) := by
          rw [hoffGpBV]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, haGp,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          dsimp only [offGk]; omega
        have hoffGwBV : ((offLpBV + 5 * pBV * 8) +
            (((ngBV + 1) * 4 + 7) &&& ~~~(7 : BitVec 64))) +
            ((ngBV * 4 + 7) &&& ~~~(7 : BitVec 64)) = BitVec.ofNat 64 (8 * offGw) := by
          rw [hoffGkBV]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, haGk,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          dsimp only [offGw]; omega
        have hgpBound : ngBV.toNat + 1 ≤ 2 * wGp := by
          have h1 := bwenAlign8_div8_mul8 ((ngBV.toNat + 1) * 4)
          dsimp only [wGp, bwenAlign8] at h1 ⊢; omega
        have hgkBound : ngBV.toNat ≤ 2 * wGk := by
          have h1 := bwenAlign8_div8_mul8 (ngBV.toNat * 4)
          dsimp only [wGk, bwenAlign8] at h1 ⊢; omega
        let gpWs := unpackU64ToU32 ((pws.drop offGp).take wGp)
        let gkWs := unpackU64ToU32 ((pws.drop offGk).take wGk)
        let gwWs := (pws.drop offGw).take ngBV.toNat
        have hgpL : gpWs.length = 2 * wGp := by
          dsimp only [gpWs]; rw [unpackU64ToU32_length, List.length_take, List.length_drop]; omega
        have hgkL : gkWs.length = 2 * wGk := by
          dsimp only [gkWs]; rw [unpackU64ToU32_length, List.length_take, List.length_drop]; omega
        have hgwL : gwWs.length = ngBV.toNat := by
          dsimp only [gwWs]; rw [List.length_take, List.length_drop]; omega
        have hmGrp : (array (t := i32) (probPtr + (offLpBV + 5 * pBV * 8)) gpWs ⋆
            array (t := i32) (probPtr + (offLpBV + 5 * pBV * 8 +
              (((ngBV + 1) * 4 + 7) &&& ~~~(7 : BitVec 64)))) gkWs ⋆
            array64 (probPtr + (offLpBV + 5 * pBV * 8 +
              (((ngBV + 1) * 4 + 7) &&& ~~~(7 : BitVec 64)) +
              ((ngBV * 4 + 7) &&& ~~~(7 : BitVec 64)))) gwWs ⋆
            (array64 probPtr (pws.take offGp) ⋆
             array64 (probPtr + BitVec.ofNat 64 (8 * (offGw + ngBV.toNat)))
               (pws.drop (offGw + ngBV.toNat)) ⋆ R)) m := by
          rw [hoffGwBV, hoffGkBV, hoffGpBV]
          rw [prob_grp_split_mem probPtr pws offGp wGp wGk ngBV.toNat (by omega)] at hm
          exact sep_cast hm (by fperm)
        clear hm
        sym =>
          fjoin (fun _ mE => mE = m)
          · tactic => rename_i mE hE; subst hE; exact hErr0
          · fsteps_nogrp
            · tactic => rfl
            · tactic => rfl
            · ftactic =>
                  have hg0Eq : (gpWs.getD 0 0#32).toNat = 0 := by
                    have h0 : BitVec.setWidth 64 (gpWs[0]'(by omega)) = 0#64 := by assumption
                    have h0n := congrArg BitVec.toNat h0
                    rwa [setWidth64_toNat_32, getElem_eq_getD gpWs 0#32 (by omega) rfl] at h0n
                  have hgLast : (gpWs.getD ngBV.toNat 0#32).toNat = pBV.toNat := by
                    have hL : BitVec.setWidth 64 (gpWs[ngBV.toNat]'(by omega)) = pBV := by
                      assumption
                    have hLn := congrArg BitVec.toNat hL
                    rwa [setWidth64_toNat_32, getElem_eq_getD gpWs 0#32 (by omega) rfl] at hLn
                  refine wp_loop_inv_same (ts := [i64])
                    (fun (g, ()) => g.toNat ≤ ngBV.toNat ∧
                      ∀ k < g.toNat,
                        (gpWs.getD k 0#32).toNat < (gpWs.getD (k + 1) 0#32).toNat ∧
                        (gkWs.getD k 0#32).toNat ≤ 2 ∧
                        f64IsFinite (gwWs.getD k 0#64) = true ∧
                        0 ≤ f64ValRat (gwWs.getD k 0#64))
                    (fun (g, ()) => ngBV.toNat - g.toNat)
                    (fun _ _ => by
                      sym =>
                        fsteps_nogrp
                        tactic => exact ⟨Nat.zero_le _, fun k hk => by
                          rw [show (0 : BitVec 64).toNat = 0 from rfl] at hk; omega⟩)
                    (fun _ (g, ()) ⟨hgLe, hgPrev⟩ ih => by
                      sym =>
                        fsteps_nogrp
                        · -- g < ng
                          ftactic =>
                            have hgLt : g.toNat < ngBV.toNat := by assumption
                            sym =>
                              fjoin (fun _ mE => mE = m)
                              · tactic => rename_i mE hE; subst hE; exact hErr1
                              · fsteps_nogrp
                                all_goals tactic =>
                                  first
                                  | rfl
                                  | (have hg1 := bv64_add1_toNat g (by omega); rw [hg1]; omega)
                                  | (have hg1 := bv64_add1_toNat g (by omega)
                                     have hltG : (gpWs.getD g.toNat 0#32).toNat <
                                         (gpWs.getD (g.toNat + 1) 0#32).toNat := by
                                       have hlt : (gpWs[g.toNat]'(by omega)).toNat <
                                           (gpWs[g.toNat + 1]'(by omega)).toNat := by assumption
                                       rwa [getElem_eq_getD gpWs 0#32 (by omega) rfl,
                                         getElem_eq_getD gpWs 0#32 (by omega) rfl] at hlt
                                     have hkd2 : (gkWs.getD g.toNat 0#32).toNat ≤ 2 := by
                                       let a1 := 4 * (ngBV.toNat + 1) + 7 &&& 18446744073709551608
                                       have h1 : (gkWs[(4 * g.toNat + a1 - a1) / 4]'(by
                                           omega)).toNat ≤ 2 := by assumption
                                       have hidx : (4 * g.toNat + a1 - a1) / 4 = g.toNat := by
                                         omega
                                       simp only [hidx] at h1
                                       rwa [← getElem_eq_getD gkWs 0#32 (by omega) rfl]
                                     have hwf : f64IsFinite (gwWs.getD g.toNat 0#64) = true := by
                                       let a1 := 4 * (ngBV.toNat + 1) + 7 &&& 18446744073709551608
                                       let a2 := 4 * ngBV.toNat + 7 &&& 18446744073709551608
                                       have h1 : ¬(gwWs[(8 * g.toNat + a2 + a1 - (a2 + a1)) / 8]'(
                                           by omega) &&&
                                           9218868437227405312 = 9218868437227405312) := by
                                         assumption
                                       have hidx : (8 * g.toNat + a2 + a1 - (a2 + a1)) / 8 =
                                           g.toNat := by omega
                                       simp only [hidx] at h1
                                       rw [← getElem_eq_getD gwWs 0#64 (by omega) rfl]
                                       exact (f64IsFinite_iff_expMask _).mpr h1
                                     have hwnn : 0 ≤ f64ValRat (gwWs.getD g.toNat 0#64) := by
                                       let a1 := 4 * (ngBV.toNat + 1) + 7 &&& 18446744073709551608
                                       let a2 := 4 * ngBV.toNat + 7 &&& 18446744073709551608
                                       have h1 : fcmpLeaf FCmpOp.ge Fmt.d
                                           (gwWs[(8 * g.toNat + a2 + a1 - (a2 + a1)) / 8]'(
                                             by omega))
                                           0 = true := by assumption
                                       have hidx : (8 * g.toNat + a2 + a1 - (a2 + a1)) / 8 =
                                           g.toNat := by omega
                                       simp only [hidx] at h1
                                       have h := (fcmpLeaf_eq_rat_ge hwf f64IsFinite_zero).mp (by
                                         rw [← getElem_eq_getD gwWs 0#64 (by omega) rfl]; exact h1)
                                       rwa [f64ValRat_zero] at h
                                     refine ⟨by rw [hg1]; omega, fun k hk => ?_⟩
                                     rw [hg1] at hk
                                     by_cases hkg : k = g.toNat
                                     · subst hkg; exact ⟨hltG, hkd2, hwf, hwnn⟩
                                     · exact hgPrev k (by omega))
                        · -- g == ng -> jump to join
                          tactic =>
                            have hgEq : g.toNat = ngBV.toNat := by
                              have hnot : ¬(g.toNat < ngBV.toNat) := by assumption
                              omega
                            exact probGrpOk_pos hngPos
                              (by
                                rw [← unpackU64ToU32_getD_eq_getU32Word pws offGp wGp 0
                                  (by omega) (by omega)]
                                exact hg0Eq)
                              (by
                                rw [← unpackU64ToU32_getD_eq_getU32Word pws offGp wGp ngBV.toNat
                                  (by omega) (by omega)]
                                exact hgLast)
                              fun k => by
                                obtain ⟨hlt, hk2, hwf, hwnn⟩ := hgPrev k.val (by omega)
                                have hgwEq :
                                    gwWs.getD k.val 0#64 = pws.getD (offGw + k.val) 0#64 := by
                                  dsimp only [gwWs]
                                  rw [← getElem_eq_getD _ 0#64 (by simp; omega) rfl,
                                    List.getElem_take, List.getElem_drop,
                                    getElem_eq_getD pws 0#64 (by omega) rfl]
                                rw [hgwEq] at hwf hwnn
                                refine ⟨?_, ?_, hwf, hwnn⟩
                                · rw [← unpackU64ToU32_getD_eq_getU32Word pws offGp wGp k.val
                                      (by omega) (by omega),
                                    ← unpackU64ToU32_getD_eq_getU32Word pws offGp wGp (k.val + 1)
                                      (by omega) (by omega)]
                                  exact hlt
                                · rw [← unpackU64ToU32_getD_eq_getU32Word pws offGk wGk k.val
                                      (by omega) (by omega)]
                                  exact hk2)
    · -- ng == 0
      tactic =>
        have hnot : ¬((0 : BitVec 64).toNat < ngBV.toNat) := by assumption
        have hng0 : ngBV.toNat = 0 := by
          rw [show (0 : BitVec 64).toNat = 0 from rfl] at hnot; omega
        rw [hng0]
        exact probGrpOk_zero pws hp1

private theorem list_drop_take_one (xs : List (BitVec 64)) (i : Nat) (hi : i < xs.length) :
    (xs.drop i).take 1 = [xs.getD i 0#64] := by
  refine List.ext_getElem (by simp; omega) fun k hk1 hk2 => ?_
  have hk0 : k = 0 := by simp at hk2; omega
  subst hk0; simp [getElem_eq_getD xs 0#64 hi rfl]

private theorem vp_s7_slice_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen outBwn1 offLpBV : BitVec 64} {pws outWs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} {offLp : Nat} {kNext : Expr Val Cont [i64]}
    (hoffLpEq : offLpBV.toNat = 8 * offLp) (hplen : plen.toNat = pws.length * 8)
    (hplen60 : plen.toNat < 2 ^ 60) (hoffLe : offLp ≤ pws.length)
    (houtL : outWs.length = pws.length)
    (hm : (array64 probPtr pws ⋆ array64 outBwn1 outWs ⋆ R) m)
    (hNext : ∀ (outWs' : List (BitVec 64)) (m' : Mem 64),
      outWs'.length = pws.length →
      (array64 probPtr pws ⋆ array64 outBwn1 outWs' ⋆ R) m' →
      outWs'.take offLp = outWs.take offLp →
      outWs'.drop offLp = pws.drop offLp →
      wp Γ Q X kNext m') :
    wp Γ Q X (vpS7Slice probPtr plen outBwn1 offLpBV kNext) m := by
  unfold vpS7Slice
  refine wp_loop_inv (ts := [i64])
    (fun (off, ()) mL =>
      ∃ outCur : List (BitVec 64),
        outCur.length = pws.length ∧
        (array64 probPtr pws ⋆ array64 outBwn1 outCur ⋆ R) mL ∧
        off.toNat % 8 = 0 ∧ 8 * offLp ≤ off.toNat ∧ off.toNat ≤ pws.length * 8 ∧
        outCur.take offLp = outWs.take offLp ∧
        ∀ k : Nat, offLp ≤ k → k < off.toNat / 8 → outCur.getD k 0#64 = pws.getD k 0#64)
    (fun (off, ()) _ => pws.length * 8 - off.toNat)
    (fun _ _ => by
      sym =>
        fsteps_nogrp
        tactic =>
          exact ⟨outWs, houtL, hm, by rw [hoffLpEq]; omega, by omega, by omega, rfl,
            fun k hk1 hk2 => by rw [hoffLpEq] at hk2; omega⟩)
    (fun _ (off, ()) mL ⟨outCur, houtCurL, hmL, hmod8, hoffGe, hoffLeB, htkEq, hPrev⟩ ih => by
      sym =>
        fsteps_nogrp
        · -- off < plen: copy 1 word at off
          ftactic =>
            have hlt : off.toNat < plen.toNat := by assumption
            let idx := off.toNat / 8
            have hidxLt : idx < pws.length := by dsimp only [idx]; omega
            have h8idx : off = BitVec.ofNat 64 (8 * idx) := by
              apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              dsimp only [idx]; omega
            have hmStep : (cell64 (probPtr + off) (pws.getD idx 0#64) ⋆
                cell64 (outBwn1 + off) (outCur.getD idx 0#64) ⋆
                (array64 probPtr (pws.take idx) ⋆
                 array64 (probPtr + BitVec.ofNat 64 (8 * (idx + 1))) (pws.drop (idx + 1)) ⋆
                 array64 outBwn1 (outCur.take idx) ⋆
                 array64 (outBwn1 + BitVec.ofNat 64 (8 * (idx + 1)))
                   (outCur.drop (idx + 1)) ⋆ R)) mL := by
              rw [h8idx]
              have hp1 := array64_split_at' probPtr pws idx (by omega)
              have hp2 := array64_split_at' (probPtr + BitVec.ofNat 64 (8 * idx))
                (pws.drop idx) 1 (by simp; omega)
              have ho1 := array64_split_at' outBwn1 outCur idx (by omega)
              have ho2 := array64_split_at' (outBwn1 + BitVec.ofNat 64 (8 * idx))
                (outCur.drop idx) 1 (by simp; omega)
              have htp := list_drop_take_one pws idx hidxLt
              have hto := list_drop_take_one outCur idx (by omega)
              rw [htp, List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
                show 8 * idx + 8 * 1 = 8 * (idx + 1) by omega] at hp2
              rw [hto, List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
                show 8 * idx + 8 * 1 = 8 * (idx + 1) by omega] at ho2
              simp only [array64, sep_emp] at hp2 ho2
              rw [hp1, hp2, ho1, ho2] at hmL; exact sep_cast hmL (by fperm)
            clear hmL
            sym =>
              fsteps_nogrp
              fjoin (fun _ mS =>
                (cell64 (probPtr + off) (pws.getD idx 0#64) ⋆
                 cell64 (outBwn1 + off) (pws.getD idx 0#64) ⋆
                 (array64 probPtr (pws.take idx) ⋆
                  array64 (probPtr + BitVec.ofNat 64 (8 * (idx + 1))) (pws.drop (idx + 1)) ⋆
                  array64 outBwn1 (outCur.take idx) ⋆
                  array64 (outBwn1 + BitVec.ofNat 64 (8 * (idx + 1)))
                    (outCur.drop (idx + 1)) ⋆ R)) mS)
              · fsteps_nogrp
                · tactic =>
                    have ho8 : (off + (8 : BitVec 64)).toNat = off.toNat + 8 := by
                      rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    rw [ho8]; omega
                · tactic =>
                    rename_i m' hm'
                    have ho8 : (off + (8 : BitVec 64)).toNat = off.toNat + 8 := by
                      rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl,
                        Nat.mod_eq_of_lt (by omega)]
                    let outNext := outCur.set idx (pws.getD idx 0#64)
                    have houtNextL : outNext.length = pws.length := by
                      dsimp only [outNext]; simp [houtCurL]
                    have hm'Join : (array64 probPtr pws ⋆ array64 outBwn1 outNext ⋆ R) m' := by
                      have hp1 := array64_split_at' probPtr pws idx (by omega)
                      have hp2 := array64_split_at' (probPtr + BitVec.ofNat 64 (8 * idx))
                        (pws.drop idx) 1 (by simp; omega)
                      have htp := list_drop_take_one pws idx hidxLt
                      rw [htp, List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add,
                        show 8 * idx + 8 * 1 = 8 * (idx + 1) by omega] at hp2
                      simp only [array64, sep_emp] at hp2
                      have ho1 := array64_split_at' outBwn1 outNext idx (by omega)
                      have ho2 := array64_split_at' (outBwn1 + BitVec.ofNat 64 (8 * idx))
                        (outNext.drop idx) 1 (by simp; omega)
                      have htkO : outNext.take idx = outCur.take idx := by
                        dsimp only [outNext]; exact List.take_set_of_le (Nat.le_refl idx)
                      have hdrO : outNext.drop (idx + 1) = outCur.drop (idx + 1) := by
                        dsimp only [outNext]; exact List.drop_set_of_lt (Nat.lt_succ_self idx)
                      have hto : (outNext.drop idx).take 1 = [pws.getD idx 0#64] := by
                        have h := list_drop_take_one outNext idx (by omega)
                        rwa [← getElem_eq_getD outNext 0#64 (by omega) rfl,
                          show outNext[idx]'(by omega) = pws.getD idx 0#64 by
                            dsimp only [outNext]
                            exact List.getElem_set_self (by rw [List.length_set, houtCurL]; omega)]
                          at h
                      rw [hto, List.drop_drop, hdrO, BitVec.add_assoc, ← BitVec.ofNat_add,
                        show 8 * idx + 8 * 1 = 8 * (idx + 1) by omega] at ho2
                      simp only [array64, sep_emp] at ho2
                      rw [hp1, hp2, ho1, htkO, ho2, ← h8idx]
                      exact sep_cast hm' (by fperm)
                    refine ⟨outNext, houtNextL, hm'Join, by rw [ho8]; omega, by rw [ho8]; omega,
                      by rw [ho8]; omega, ?_, ?_⟩
                    · dsimp only [outNext]
                      rw [List.take_set_of_le (by dsimp only [idx]; omega), htkEq]
                    · intro k hk1 hk2
                      rw [ho8] at hk2
                      have hdiv : (off.toNat + 8) / 8 = idx + 1 := by dsimp only [idx]; omega
                      rw [hdiv] at hk2
                      by_cases hki : k = idx
                      · subst hki; dsimp only [outNext]
                        rw [← getElem_eq_getD (outCur.set idx (pws.getD idx 0#64)) 0#64
                              (by rw [List.length_set, houtCurL]; omega) rfl,
                          List.getElem_set_self (by rw [List.length_set, houtCurL]; omega)]
                      · dsimp only [outNext]
                        rw [← getElem_eq_getD (outCur.set idx (pws.getD idx 0#64)) 0#64
                              (by rw [List.length_set, houtCurL]; omega) rfl,
                          List.getElem_set_ne (by omega) (by rw [List.length_set, houtCurL]; omega),
                          getElem_eq_getD outCur 0#64 (by omega) rfl]
                        exact hPrev k hk1 (by omega)
              · fsteps_nogrp
                tactic =>
                  have hpeq : ∀ h, pws[off.toNat / 8]'h = pws.getD idx 0#64 := fun h =>
                    getElem_eq_getD pws 0#64 h rfl
                  simp only [hpeq] at *; framecalc
        · -- off == plen -> kNext
          tactic =>
            have hge : ¬(off.toNat < plen.toNat) := by assumption
            have hoffEnd : off.toNat = pws.length * 8 := by omega
            refine hNext outCur mL houtCurL hmL htkEq ?_
            refine List.ext_getElem (by simp [houtCurL]) fun k hk1 hk2 => ?_
            simp only [List.length_drop, houtCurL] at hk1
            rw [List.getElem_drop, List.getElem_drop,
              getElem_eq_getD outCur 0#64 (by omega) rfl,
              getElem_eq_getD pws 0#64 (by omega) rfl]
            exact hPrev (offLp + k) (by omega) (by rw [hoffEnd]; omega))

private theorem vp_s8_hdr_emit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {probPtr plen workPtr nBV pBV modeBV deltaHatBit : BitVec 64}
    {pws hdrWs' outWs' : List (BitVec 64)} {R : Mem 64 → Prop} {m' : Mem 64}
    (hp8 : 8 ≤ pws.length) (hhdr'L : hdrWs'.length = 8) (hout'L : outWs'.length = pws.length)
    (hm' : (array64 workPtr hdrWs' ⋆ array64 probPtr pws ⋆
      array64 (workPtr + 64#64) outWs' ⋆ R) m')
    (hDone : ∀ (outCur : List (BitVec 64)) (mEnd : Mem 64),
      outCur.length = pws.length →
      outCur.take 8 = pws.take 8 →
      outCur.drop 8 = outWs'.drop 8 →
      (array64 workPtr
          [1#64, hdrWs'.getD 0 0#64, hdrWs'.getD 1 0#64, deltaHatBit, modeBV, nBV, pBV, plen] ⋆
        array64 probPtr pws ⋆ array64 (workPtr + 64#64) outCur ⋆ R) mEnd →
      Q (1#64, ()) mEnd) :
    wp Γ Q X (vpHdrEmit probPtr plen workPtr nBV pBV modeBV deltaHatBit (workPtr + 64#64)) m' := by
  unfold vpHdrEmit
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv (ts := [i64])
        (fun (hw, ()) mL =>
          ∃ outCur : List (BitVec 64),
            outCur.length = pws.length ∧
            (array64 workPtr hdrWs' ⋆ array64 probPtr pws ⋆
              array64 (workPtr + 64#64) outCur ⋆ R) mL ∧
            hw.toNat ≤ 8 ∧
            outCur.drop 8 = outWs'.drop 8 ∧
            ∀ k < hw.toNat, outCur.getD k 0#64 = pws.getD k 0#64)
        (fun (hw, ()) _ => 8 - hw.toNat)
        (fun _ _ => by
          sym =>
            fsteps_nogrp
            tactic =>
              exact ⟨outWs', hout'L, hm', Nat.zero_le _, rfl,
                fun k hk => by rw [show (0 : BitVec 64).toNat = 0 from rfl] at hk; omega⟩)
        (fun _ (hw, ()) mL ⟨outCur, houtCurL, hmL, hhwLe, hdrop8, hhwPrev⟩ ih => by
          sym =>
            fsteps_nogrp
            · -- hw < 8: copy 1 header word
              ftactic =>
                have hlt : hw.toNat < (8 : BitVec 64).toNat := by assumption
                rw [show (8 : BitVec 64).toNat = 8 from rfl] at hlt
                have hh1 : (hw + (1 : BitVec 64)).toNat = hw.toNat + 1 := by
                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                sym =>
                  fjoin (fun _ mS =>
                    (array64 workPtr hdrWs' ⋆ array64 probPtr pws ⋆
                     array64 (workPtr + 64#64)
                       (outCur.set hw.toNat (pws[hw.toNat]'(by omega))) ⋆ R) mS)
                  · fsteps_nogrp
                    · tactic => rw [hh1]; omega
                    · tactic =>
                        rename_i mS hmS
                        let oc' := outCur.set hw.toNat (pws[hw.toNat]'(by omega))
                        refine ⟨oc', by simp [oc', houtCurL], hmS, by rw [hh1]; omega, ?_, ?_⟩
                        · rw [List.drop_set_of_lt (by omega), hdrop8]
                        · intro k hk; rw [hh1] at hk
                          by_cases hkw : k = hw.toNat
                          · subst hkw
                            rw [← getElem_eq_getD oc' 0#64
                                  (by simp [oc', houtCurL]; omega) rfl,
                              List.getElem_set_self (by rw [List.length_set, houtCurL]; omega),
                              getElem_eq_getD pws 0#64 (by omega) rfl]
                          · rw [← getElem_eq_getD oc' 0#64
                                  (by simp [oc', houtCurL]; omega) rfl,
                              List.getElem_set_ne (by omega)
                                (by rw [List.length_set, houtCurL]; omega),
                              getElem_eq_getD outCur 0#64 (by omega) rfl]
                            exact hhwPrev k (by omega)
                  · fsteps_nogrp
                    tactic => framecalc
            · -- hw == 8: write 64-byte certified header & return 1
              ftactic =>
                rw [array64_hdr8_split hhdr'L] at hmL
                clear hm'
                sym =>
                  fsteps
                  tactic =>
                    rename_i mEnd hmEnd
                    have hhw8 : hw.toNat = 8 := by
                      have hnot : ¬(hw.toNat < (8 : BitVec 64).toNat) := by assumption
                      rw [show (8 : BitVec 64).toNat = 8 from rfl] at hnot; omega
                    have hh0 : hdrWs'[0]'(by omega) = hdrWs'.getD 0 0#64 :=
                      getElem_eq_getD hdrWs' 0#64 (by omega) rfl
                    have hh1 : hdrWs'[1]'(by omega) = hdrWs'.getD 1 0#64 :=
                      getElem_eq_getD hdrWs' 0#64 (by omega) rfl
                    have hhdrCopy : outCur.take 8 = pws.take 8 := by
                      refine List.ext_getElem (by simp [houtCurL]) fun k hk1 _ => ?_
                      simp only [List.length_take, houtCurL] at hk1
                      rw [List.getElem_take, List.getElem_take,
                        getElem_eq_getD outCur 0#64 (by omega) rfl,
                        getElem_eq_getD pws 0#64 (by omega) rfl]
                      exact hhwPrev k (by omega)
                    refine hDone outCur mEnd houtCurL hhdrCopy hdrop8 ?_
                    rw [hh0, hh1] at hmEnd
                    rw [← array64_hdr8_join]
                    exact sep_cast hmEnd (by fperm))

private theorem vp_shift_err_cast {n1 n2 : Nat} (h : n1 = n2) (mode : ShiftMode) (δ e2 em : Rat)
    (yIn1 yOut1 : RVec n1) (yIn2 yOut2 : RVec n2)
    (hIn : ∀ i : Fin n2, yIn1 ⟨i.val, by omega⟩ = yIn2 i)
    (hOut : ∀ i : Fin n2, yOut1 ⟨i.val, by omega⟩ = yOut2 i)
    (h2 : normSq (vecSub yOut2 (shiftOpVec mode n2 δ yIn2)) ≤ e2)
    (hInf : ∀ i : Fin n2, (yOut2 i - shiftOpVec mode n2 δ yIn2 i).abs ≤ em) :
    normSq (vecSub yOut1 (shiftOpVec mode n1 δ yIn1)) ≤ e2 ∧
    ∀ i : Fin n1, (yOut1 i - shiftOpVec mode n1 δ yIn1 i).abs ≤ em := by
  subst h
  have heqIn : yIn1 = yIn2 := funext hIn
  have heqOut : yOut1 = yOut2 := funext hOut
  rw [heqIn, heqOut]; exact ⟨h2, hInf⟩

private theorem vp_s8_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hApplyVec : Γ.Has "bwen_shf_apply_vec" bwenShfApplyVecSpec)
    {probPtr plen shfPtr workPtr wlen nBV pBV ngBV npBV modeBV deltaHatBit deltaMaxBit : BitVec 64}
    {mode : ShiftMode} {pb sb wb : List UInt8}
    {pws sws hdrWs outWs : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hworkNe : workPtr ≠ 0#64) (hworkAl : (workPtr &&& 7#64) = 0#64)
    (hpl : plen.toNat = pb.length) (hwl : wlen.toNat = wb.length)
    (hfit : 64 + pb.length ≤ wb.length) (hwb60 : wb.length < 2 ^ 60)
    (hpwsB : bytes64 pws = pb) (hswsB : bytes64 sws = sb)
    (hn2 : 2 ≤ nBV.toNat) (hnM : nBV.toNat ≤ bwenMaxDim)
    (hp1 : 1 ≤ pBV.toNat) (hpM : pBV.toNat ≤ bwenMaxDim) (hng : ngBV.toNat ≤ pBV.toNat)
    (hnp : npBV.toNat = nBV.toNat * pBV.toNat)
    (hpwsL : pws.length * 8 = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat)
    (hpLenEq : pb.length = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat)
    (hhdrL : hdrWs.length = 8) (houtL : outWs.length = pws.length)
    (hmagP : pws.getD 0 0#64 = bwenWireMagic) (hverP : pws.getD 1 0#64 = bwenWireVersion)
    (hnP : pws.getD 2 0#64 = nBV) (hpP : pws.getD 3 0#64 = pBV) (hngP : pws.getD 4 0#64 = ngBV)
    (hflP : pws.getD 5 0#64 = 0#64)
    (htotP : (pws.getD 7 0#64).toNat = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat)
    (hswL : sws.length = 4) (hs0 : sws.getD 0 0#64 = shf1WireMagic)
    (hs1v : (sws.getD 1 0#64 &&& 0xFFFFFFFF#64) = shf1WireVersion)
    (hs1m : sws.getD 1 0#64 >>> 32#64 = modeBV)
    (hdecM : decodeShiftMode modeBV.toNat = some mode)
    (hmBV : modeBV = BitVec.ofNat 64 (shiftModeToNat mode))
    (hs2 : sws.getD 2 0#64 = deltaHatBit) (hs3 : sws.getD 3 0#64 = deltaMaxBit)
    (hdHatF : f64IsFinite deltaHatBit = true) (hdMaxF : f64IsFinite deltaMaxBit = true)
    (hdMax0 : 0 ≤ f64ValRat deltaMaxBit) (hdMax4 : f64ValRat deltaMaxBit ≤ shf1MaxDelta)
    (hdAbs : (f64ValRat deltaHatBit).abs ≤ f64ValRat deltaMaxBit)
    (hxCopy : ∀ k < npBV.toNat,
      f64IsFinite (pws.getD (8 + k) 0#64) = true ∧
      outWs.getD (8 + k) 0#64 = pws.getD (8 + k) 0#64)
    (htailLp : probNonnegVecOk pws pBV.toNat (8 + npBV.toNat + nBV.toNat) = true)
    (htailLn : probNonnegVecOk pws pBV.toNat (8 + npBV.toNat + nBV.toNat + pBV.toNat) = true)
    (htailRho : probNonnegVecOk pws pBV.toNat
      (8 + npBV.toNat + nBV.toNat + pBV.toNat + pBV.toNat) = true)
    (htailBox : probBoxOk pws pBV.toNat
      (8 + npBV.toNat + nBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat)
      (8 + npBV.toNat + nBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat) = true)
    (htailGrp : probGrpOk pws pBV.toNat ngBV.toNat
      (8 + npBV.toNat + nBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat)
      (8 + npBV.toNat + nBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat +
        bwenAlign8 ((ngBV.toNat + 1) * 4) / 8)
      (8 + npBV.toNat + nBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat +
        bwenAlign8 ((ngBV.toNat + 1) * 4) / 8 + bwenAlign8 (ngBV.toNat * 4) / 8) = true)
    (htailCopy : outWs.drop (8 + npBV.toNat + nBV.toNat) = pws.drop (8 + npBV.toNat + nBV.toNat))
    (hm : (array64 workPtr hdrWs ⋆ array64 probPtr pws ⋆ bytes shfPtr sb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m)
    (hQ : ∀ (rc : BitVec 64) (wb' : List UInt8) (m' : Mem 64),
      wb'.length = wb.length → (rc = 0#64 ∨ rc = 1#64) →
      (bytes probPtr pb ⋆ bytes shfPtr sb ⋆ bytes workPtr wb' ⋆ R) m' →
      (rc = 1#64 → BwenVarProShiftWitness pb sb wb') → Q (rc, ()) m') :
    wp Γ Q X
      (vpS8 probPtr plen workPtr wlen nBV pBV npBV modeBV deltaHatBit (workPtr + 64#64)) m := by
  have hszEq := bwenProbBytesSize_eq_of_valid (by omega) hnM hp1 hpM hng
  have hpLenGe : 8 + npBV.toNat + nBV.toNat ≤ pws.length := by
    rw [hszEq] at hpwsL; unfold bwenWireHdrBytes at hpwsL; split at hpwsL <;> omega
  have hnpLt : npBV.toNat + nBV.toNat < 2 ^ 56 := by
    unfold bwenMaxDim at hnM hpM
    have hmul : nBV.toNat * pBV.toNat ≤ 1048576 * 1048576 := Nat.mul_le_mul hnM hpM
    omega
  have hPbMem : array64 probPtr pws = bytes probPtr pb := by
    rw [array64_eq_bytes probPtr pws (by omega), hpwsB]
  have hyInAddr : probPtr + 64 + npBV * 8 = probPtr + BitVec.ofNat 64 (8 * (8 + npBV.toNat)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hnp8 : (npBV * 8).toNat = npBV.toNat * 8 := by
      rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, show (64 : BitVec 64).toNat = 64 from rfl, hnp8,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hyOutAddr : workPtr + 64#64 + 64 + npBV * 8 =
      workPtr + BitVec.ofNat 64 (128 + 8 * npBV.toNat) := by
    rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hnp8 : (npBV * 8).toNat = npBV.toNat * 8 := by
      rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
    have h1 : ((64 : BitVec 64) + npBV * 8).toNat = 64 + npBV.toNat * 8 := by
      rw [BitVec.toNat_add, show (64 : BitVec 64).toNat = 64 from rfl, hnp8,
        Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl, h1,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hmodeLe : modeBV.toNat ≤ 1 := by
    rw [hmBV, BitVec.toNat_ofNat]; cases mode <;> decide
  unfold vpS8
  sym =>
    fsteps_nogrp
    ftactic =>
      refine head_wp_call (vs := (probPtr + 64 + npBV * 8,
        workPtr + 64#64 + 64 + npBV * 8, nBV, deltaHatBit, modeBV, workPtr, ())) rfl
        (hApplyVec _ _ _ _ ⟨fun _ => by
          sym =>
            fsteps_nogrp
            ftactic =>
              rw [hPbMem] at hm
              exact wp_err_nonfin hworkNe hworkAl hwl hfit hhdrL (by omega) hwb60 hm hQ,
        fun _ _ _ _ _ _ => ?_⟩)
      rw [hyInAddr, hyOutAddr]
      have hPsp1 := array64_split_at' probPtr pws (8 + npBV.toNat) (by omega)
      have hPsp2 := array64_split_at' (probPtr + BitVec.ofNat 64 (8 * (8 + npBV.toNat)))
        (pws.drop (8 + npBV.toNat)) nBV.toNat (by simp; omega)
      have hWsp := work_split_for_apply_vec workPtr hdrWs outWs npBV.toNat nBV.toNat hhdrL
        (by omega) hnpLt
      let yIn := (pws.drop (8 + npBV.toNat)).take nBV.toNat
      let yOut0 := (outWs.drop (8 + npBV.toNat)).take nBV.toNat
      let err10 := hdrWs ++ outWs.take 2
      let outMid6 := (outWs.drop 2).take 6
      let outX := (outWs.drop 8).take npBV.toNat
      let outTail := outWs.drop (8 + npBV.toNat + nBV.toNat)
      have hmCall : (array64 (workPtr + BitVec.ofNat 64 (128 + 8 * npBV.toNat)) yOut0 ⋆
          array64 workPtr err10 ⋆
          array64 (probPtr + BitVec.ofNat 64 (8 * (8 + npBV.toNat))) yIn ⋆
          (array64 (workPtr + 80#64) outMid6 ⋆ array64 (workPtr + 128#64) outX ⋆
           array64 (workPtr + BitVec.ofNat 64 (128 + 8 * (npBV.toNat + nBV.toNat))) outTail ⋆
           array64 probPtr (pws.take (8 + npBV.toNat)) ⋆
           array64 (probPtr + BitVec.ofNat 64 (8 * (8 + npBV.toNat)) +
             BitVec.ofNat 64 (8 * nBV.toNat)) (pws.drop (8 + npBV.toNat + nBV.toNat)) ⋆
           bytes shfPtr sb ⋆
           bytes (workPtr + BitVec.ofNat 64 (64 + pb.length))
             (wb.drop (64 + pb.length)) ⋆ R)) m := by
        have hm' := hm
        have h1 : (array64 workPtr hdrWs ⋆ array64 (workPtr + 64#64) outWs) = _ := hWsp
        have hm2 : ((array64 workPtr hdrWs ⋆ array64 (workPtr + 64#64) outWs) ⋆
            array64 probPtr pws ⋆ bytes shfPtr sb ⋆
            bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m :=
          sep_cast hm' (by fperm)
        rw [h1, hPsp1, hPsp2, List.drop_drop] at hm2
        exact sep_cast hm2 (by fperm)
      refine ⟨yIn, yOut0, err10, _, hmCall, by dsimp only [yIn]; simp; omega,
        by dsimp only [yOut0]; simp [houtL]; omega,
        by dsimp only [err10]; simp [hhdrL, houtL]; omega,
        fun ok yOut' err10' m' hyO'L herr10'L hm' hAppOk => ?_⟩
      have houtXL : outX.length = npBV.toNat := by dsimp only [outX]; simp [houtL]; omega
      have houtMidL : outMid6.length = 6 := by dsimp only [outMid6]; simp [houtL]; omega
      obtain ⟨hhdr'L, hout'L0, hrejoinW⟩ :=
        work_rejoin_from_apply_vec workPtr err10' outMid6 outX yOut'
        outTail herr10'L houtMidL (by rw [houtXL, hyO'L]; exact hnpLt)
      let hdrWs' := err10'.take 8
      let outWs' := err10'.drop 8 ++ outMid6 ++ outX ++ yOut' ++ outTail
      have hout'L : outWs'.length = pws.length := by
        dsimp only [outWs']; rw [hout'L0, houtXL, hyO'L]; dsimp only [outTail]; simp [houtL]; omega
      have hmRejoined : (array64 workPtr hdrWs' ⋆ array64 probPtr pws ⋆ bytes shfPtr sb ⋆
          array64 (workPtr + 64#64) outWs' ⋆
          bytes (workPtr + BitVec.ofNat 64 (64 + pb.length))
          (wb.drop (64 + pb.length)) ⋆ R) m' := by
        have hPback : (array64 probPtr (pws.take (8 + npBV.toNat)) ⋆
            array64 (probPtr + BitVec.ofNat 64 (8 * (8 + npBV.toNat))) yIn ⋆
            array64 (probPtr + BitVec.ofNat 64 (8 * (8 + npBV.toNat)) +
              BitVec.ofNat 64 (8 * nBV.toNat)) (pws.drop (8 + npBV.toNat + nBV.toNat))) =
            array64 probPtr pws := by
          rw [hPsp1, hPsp2, List.drop_drop, sep_assoc]
        rw [← hPback]
        have hm'' : ((array64 workPtr err10' ⋆ array64 (workPtr + 80#64) outMid6 ⋆
            array64 (workPtr + 128#64) outX ⋆
            array64 (workPtr + BitVec.ofNat 64 (128 + 8 * outX.length)) yOut' ⋆
            array64 (workPtr + BitVec.ofNat 64 (128 + 8 * (outX.length + yOut'.length))) outTail) ⋆
            (array64 probPtr (pws.take (8 + npBV.toNat)) ⋆
             array64 (probPtr + BitVec.ofNat 64 (8 * (8 + npBV.toNat))) yIn ⋆
             array64 (probPtr + BitVec.ofNat 64 (8 * (8 + npBV.toNat)) +
               BitVec.ofNat 64 (8 * nBV.toNat)) (pws.drop (8 + npBV.toNat + nBV.toNat))) ⋆
            bytes shfPtr sb ⋆
            bytes (workPtr + BitVec.ofNat 64 (64 + pb.length))
          (wb.drop (64 + pb.length)) ⋆ R) m' := by
          rw [houtXL, hyO'L]; exact sep_cast hm' (by fperm)
        rw [hrejoinW] at hm''
        exact sep_cast hm'' (by fperm)
      cases ok with
      | false =>
        sym =>
          fsteps_nogrp
          ftactic =>
            rw [hPbMem] at hmRejoined
            exact wp_err_nonfin hworkNe hworkAl hwl hfit hhdr'L (by omega) hwb60 hmRejoined hQ
      | true =>
        obtain ⟨_, _, mode', hmode', hyFins, herr2F, herr2NN, hmaxF, hmaxNN, hnsq, hlinf⟩ :=
          hAppOk rfl
        have hmeq : mode' = mode := by rw [hdecM] at hmode'; cases hmode'; rfl
        subst hmeq
        have he0Eq : hdrWs'.getD 0 0#64 = err10'.getD 0 0#64 := by
          dsimp only [hdrWs']; rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
            ← List.getD_eq_getElem?_getD]
        have he1Eq : hdrWs'.getD 1 0#64 = err10'.getD 1 0#64 := by
          dsimp only [hdrWs']; rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
            ← List.getD_eq_getElem?_getD]
        clear hm'
        have hstepT : wp Γ Q X
            (vpHdrEmit probPtr plen workPtr nBV pBV modeBV deltaHatBit (workPtr + 64#64)) m' := by
          refine vp_s8_hdr_emit_wp (by omega) hhdr'L hout'L (sep_cast hmRejoined (by fperm)) ?_
          intro outCur mEnd houtCurL hhdrCopy hdrop8 hmEnd
          let owsFinal : List (BitVec 64) :=
            [1#64, hdrWs'.getD 0 0#64, hdrWs'.getD 1 0#64, deltaHatBit, modeBV, nBV, pBV, plen]
          obtain ⟨hlenEnd, htkEnd, hdtEnd, hjoinEnd⟩ :=
            work_rejoin_hdr_body (workPtr := workPtr) (wb := wb)
              (hdrWs' := owsFinal) (outWs' := outCur) hfit rfl (by omega) hwb60
          refine hQ 1#64 _ mEnd hlenEnd (Or.inr rfl) ?_ ?_
          · rw [← hjoinEnd, ← hPbMem]
            exact sep_cast hmEnd (by fperm)
          · intro _
            have hgetDrop8 : ∀ idx : Nat, 8 ≤ idx →
                outCur.getD idx 0#64 = outWs'.getD idx 0#64 := fun idx hge => by
              have h1 := congrArg (fun l => l.getD (idx - 8) 0#64) hdrop8
              simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at h1
              have hadd : 8 + (idx - 8) = idx := by omega
              rwa [hadd] at h1
            have hXcopy' : ∀ k < nBV.toNat * pBV.toNat,
                outCur.getD (8 + k) 0#64 = pws.getD (8 + k) 0#64 := fun k hk => by
              rw [hgetDrop8 (8 + k) (by omega)]
              have h8mid : (err10'.drop 8 ++ outMid6).length = 8 := by
                simp [herr10'L, houtMidL]
              have hrew : outWs' = (err10'.drop 8 ++ outMid6) ++ (outX ++ (yOut' ++ outTail)) := by
                dsimp only [outWs']; simp only [List.append_assoc]
              rw [hrew, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega), h8mid, Nat.add_sub_cancel_left,
                List.getElem?_append_left (by rw [houtXL]; omega), ← List.getD_eq_getElem?_getD]
              have hxG : outX.getD k 0#64 = outWs.getD (8 + k) 0#64 := by
                dsimp only [outX]
                rw [← getElem_eq_getD _ 0#64 (by rw [houtXL]; omega) rfl,
                  List.getElem_take, List.getElem_drop,
                  getElem_eq_getD outWs 0#64 (by omega) rfl]
              rw [hxG]; exact (hxCopy k (by omega)).2
            have hyOutGet : ∀ i : Fin nBV.toNat,
                outCur.getD (8 + nBV.toNat * pBV.toNat + i.val) 0#64 =
                  yOut'.getD i.val 0#64 := fun i => by
              rw [hgetDrop8 _ (by omega)]
              have h8x : (err10'.drop 8 ++ outMid6 ++ outX).length = 8 + nBV.toNat * pBV.toNat := by
                simp [herr10'L, houtMidL, houtXL]; omega
              have hrew : outWs' = (err10'.drop 8 ++ outMid6 ++ outX) ++ (yOut' ++ outTail) := by
                dsimp only [outWs']; simp only [List.append_assoc]
              rw [hrew, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by omega), h8x, Nat.add_sub_cancel_left,
                List.getElem?_append_left (by rw [hyO'L]; exact i.isLt),
                ← List.getD_eq_getElem?_getD]
            have hyInGet : ∀ i : Fin nBV.toNat,
                yIn.getD i.val 0#64 =
                  pws.getD (8 + nBV.toNat * pBV.toNat + i.val) 0#64 := fun i => by
              dsimp only [yIn]
              rw [← getElem_eq_getD _ 0#64 (by simp; omega) rfl,
                List.getElem_take, List.getElem_drop,
                getElem_eq_getD pws 0#64 (by omega) rfl, hnp]
            have htailCopy' : outCur.drop (8 + nBV.toNat * pBV.toNat + nBV.toNat) =
                pws.drop (8 + nBV.toNat * pBV.toNat + nBV.toNat) := by
              have h1 : outCur.drop (8 + nBV.toNat * pBV.toNat + nBV.toNat) =
                  (outCur.drop 8).drop (nBV.toNat * pBV.toNat + nBV.toNat) := by
                rw [List.drop_drop]; congr 1; omega
              rw [h1, hdrop8, List.drop_drop,
                show 8 + (nBV.toNat * pBV.toNat + nBV.toNat) = 8 + npBV.toNat + nBV.toNat by omega]
              have h8xy : (err10'.drop 8 ++ outMid6 ++ outX ++ yOut').length =
                  8 + npBV.toNat + nBV.toNat := by
                simp [herr10'L, houtMidL, houtXL, hyO'L]; omega
              dsimp only [outWs']
              rw [List.drop_left' h8xy]
              exact htailCopy.trans (by rw [hnp])
            have hxInFin : ∀ (i : Fin nBV.toNat) (j : Fin pBV.toNat),
                f64IsFinite (pws.getD (8 + j.val * nBV.toNat + i.val) 0#64) = true := fun i j => by
              have hlt : j.val * nBV.toNat + i.val < npBV.toNat := by
                have h1 : j.val * nBV.toNat + nBV.toNat ≤ pBV.toNat * nBV.toNat := by
                  have := Nat.mul_le_mul_right nBV.toNat (show j.val + 1 ≤ pBV.toNat by omega)
                  rwa [Nat.add_mul, Nat.one_mul] at this
                rw [Nat.mul_comm pBV.toNat nBV.toNat] at h1; omega
              have hidx : 8 + j.val * nBV.toNat + i.val = 8 + (j.val * nBV.toNat + i.val) := by
                omega
              rw [hidx]; exact (hxCopy _ hlt).1
            have hyInFin : ∀ i : Fin nBV.toNat,
                f64IsFinite (pws.getD (8 + nBV.toNat * pBV.toNat + i.val) 0#64) = true :=
              fun i => by rw [← hyInGet i]; exact (hyFins i).1
            have hyOutFin : ∀ i : Fin nBV.toNat,
                f64IsFinite (outCur.getD (8 + nBV.toNat * pBV.toNat + i.val) 0#64) = true :=
              fun i => by rw [hyOutGet i]; exact (hyFins i).2
            rw [hnp] at htailLp htailLn htailRho htailBox htailGrp
            obtain ⟨P, Psh, hPn, hPp, _, hN, hsame, hdecP, hdecPsh, hXeq, hYeq⟩ :=
              decodeProbWords_of_varpro_copy hpwsL houtCurL ⟨by omega, hnM⟩ ⟨hp1, hpM⟩ hng
                hmagP hverP (congrArg BitVec.toNat hnP) (congrArg BitVec.toNat hpP)
                (congrArg BitVec.toNat hngP) hflP htotP
                hxInFin hyInFin hXcopy' hyOutFin
                htailLp htailLn htailRho htailBox htailGrp hhdrCopy htailCopy'
            have hnBVeq : nBV = BitVec.ofNat 64 P.n := by
              apply BitVec.eq_of_toNat_eq; rw [hPn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nBV.isLt]
            have hpBVeq : pBV = BitVec.ofNat 64 P.p := by
              apply BitVec.eq_of_toNat_eq; rw [hPp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt pBV.isLt]
            have hplBVeq : plen = BitVec.ofNat 64 pb.length := by
              apply BitVec.eq_of_toNat_eq; rw [hpl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have herrCast := vp_shift_err_cast hPn mode' (-f64ValRat deltaHatBit)
              (f64ValRat (err10'.getD 0 0#64)) (f64ValRat (err10'.getD 1 0#64))
              P.y (fun i : Fin P.n => Psh.y ⟨i.val, by omega⟩)
              (fun i : Fin nBV.toNat => f64ValRat (yIn.getD i.val 0#64))
              (fun i : Fin nBV.toNat => f64ValRat (yOut'.getD i.val 0#64))
              (fun i => by rw [(hYeq i).1, hyInGet i])
              (fun i => by rw [(hYeq i).2, hyOutGet i])
              hnsq hlinf
            exact ⟨pws, sws, owsFinal, outCur, P, Psh, hN, hsame, mode',
              deltaHatBit, deltaMaxBit, err10'.getD 0 0#64, err10'.getD 1 0#64,
              hpwsB, hswsB, htkEnd.symm, hdtEnd.symm, by rw [hlenEnd]; exact hfit, hdecP, hdecPsh,
              by omega, hXeq, hswL, hs0, hs1v, by rw [hs1m]; exact hdecM, hs2, hs3,
              hdHatF, hdMaxF, hdMax0, hdMax4, hdAbs,
              rfl, rfl, by dsimp only [owsFinal]; exact he0Eq,
              by dsimp only [owsFinal]; exact he1Eq,
              rfl, by dsimp only [owsFinal]; exact hmBV, by dsimp only [owsFinal]; exact hnBVeq,
              by dsimp only [owsFinal]; exact hpBVeq, by dsimp only [owsFinal]; exact hplBVeq,
              herr2F, herr2NN, hmaxF, hmaxNN, herrCast.1, herrCast.2⟩
        exact head_wp_jnz (vc := true) rfl (fun _ => hstepT) (fun h => nomatch h)

/-! ## 3. Exported Entry WP & Closed `21`-Function `Module.ok` (`<= std3`) -/

/-- **EXPORT (`bwen_varpro_shift_apply_bytes`) WP Soundness (`<= std3`, `0` sorry):**
Certifies that on return code `1#64`, `work[0..64+pb.length)` carries the 64-byte certified `SHF1`
header + `P_shifted` `BWN1` payload satisfying `BwenVarProShiftWitness pb sb wb'`. -/
public theorem bwen_varpro_shift_apply_bytes_wp {Γ : Env}
    (hApplyVec : Γ.Has "bwen_shf_apply_vec" bwenShfApplyVecSpec) :
    ∀ xs m Q X, bwenVarProShiftApplyBytesSpec xs m Q X →
      Func.wp Γ bwen_varpro_shift_apply_bytes_body xs m Q X := by
  intro (probPtr, plen, shfPtr, slen, workPtr, wlen, ()) m Q X hspec
  obtain ⟨pb, sb, wb, R, hm, hpl, hsl, hwl, hpb60, hsb60, hwb60, hQ⟩ := hspec
  unfold Func.wp
  rw [vpSplit_eq]
  refine vp_entry_slice_wp hpl hsl hwl (wp_err_buf hwl hwb60 hm hQ) ?_
  intro hworkNe hworkAl hplenMod hpb64 hsb32 hfit
  obtain ⟨pws, hpwsB, hpwsL8, hpwsArr⟩ := bytes_mod8_to_array64 (p := probPtr) hplenMod hpb60
  obtain ⟨sws, hswsB, hswsL8, hswsArr⟩ :=
    bytes_mod8_to_array64 (p := shfPtr) (by omega) hsb60
  obtain ⟨hdrWs, outWs, hhdrL, houtL8, _, _, hWorkSp⟩ :=
    work_split_hdr_body hfit hplenMod hwb60 (workPtr := workPtr)
  have hp8 : 8 ≤ pws.length := by omega
  have hsw4 : sws.length = 4 := by omega
  have houtL : outWs.length = pws.length := by omega
  have hm0 : (array64 workPtr hdrWs ⋆ bytes probPtr pb ⋆ bytes shfPtr sb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m := by
    rw [hWorkSp] at hm; exact sep_cast hm (by fperm)
  have hmP : (array64 probPtr pws ⋆ (array64 workPtr hdrWs ⋆ bytes shfPtr sb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R)) m := by
    rw [← hpwsArr] at hm0; exact sep_cast hm0 (by fperm)
  refine vp_s1_slice_wp hp8 hmP (wp_err_prob hworkNe hworkAl hwl hfit hhdrL houtL8 hwb60 hm0 hQ) ?_
  intro nBV pBV ngBV hn2 hnM hp1 hpM hng hmagP hverP hnP hpP hngP hflP
  refine vp_s2_slice_wp hn2 hnM hp1 hpM hng hp8 (by omega) hmP
    (wp_err_prob hworkNe hworkAl hwl hfit hhdrL houtL8 hwb60 hm0 hQ) ?_
  intro npBV hnp hpwsL htotP
  have hpLenEq : pb.length = bwenProbBytesSize nBV.toNat pBV.toNat ngBV.toNat := by omega
  have hmS : (array64 shfPtr sws ⋆ (array64 workPtr hdrWs ⋆ bytes probPtr pb ⋆
      array64 (workPtr + 64#64) outWs ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R)) m := by
    rw [← hswsArr] at hm0; exact sep_cast hm0 (by fperm)
  refine vp_s3_slice_wp hsw4 hmS (wp_err_shf hworkNe hworkAl hwl hfit hhdrL houtL8 hwb60 hm0 hQ) ?_
  intro modeBV deltaHatBit deltaMaxBit mode hs0 hs1v hs1m hdecM hmBV hs2 hs3
    hdHatF hdMaxF hdMax0 hdMax4 hdAbs
  have hszEq := bwenProbBytesSize_eq_of_valid (by omega) hnM hp1 hpM hng
  have hnpLt : npBV.toNat < 2 ^ 56 := by
    unfold bwenMaxDim at hnM hpM
    have hmul : nBV.toNat * pBV.toNat ≤ 1048576 * 1048576 := Nat.mul_le_mul hnM hpM; omega
  have hpLenGe5 : 8 + npBV.toNat + nBV.toNat + 5 * pBV.toNat ≤ pws.length := by
    rw [hszEq] at hpwsL; unfold bwenWireHdrBytes at hpwsL; split at hpwsL <;> omega
  have hmPO : (array64 probPtr pws ⋆ array64 (workPtr + 64#64) outWs ⋆
      (array64 workPtr hdrWs ⋆ bytes shfPtr sb ⋆
       bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R)) m :=
    sep_cast hmP (by fperm)
  refine vp_s4_slice_wp hnpLt (by omega) houtL hmPO
    (fun outWs' m' hout'L hm' => by
      have hm'0 : (array64 workPtr hdrWs ⋆ bytes probPtr pb ⋆ bytes shfPtr sb ⋆
          array64 (workPtr + 64#64) outWs' ⋆
          bytes (workPtr + BitVec.ofNat 64 (64 + pb.length))
          (wb.drop (64 + pb.length)) ⋆ R) m' := by
        rw [← hpwsArr]; exact sep_cast hm' (by fperm)
      exact wp_err_prob hworkNe hworkAl hwl hfit hhdrL (by omega) hwb60 hm'0 hQ) ?_
  intro outWs1 m1 hout1L hm1 hxCopy
  have hm1Err : (array64 workPtr hdrWs ⋆ bytes probPtr pb ⋆ bytes shfPtr sb ⋆
      array64 (workPtr + 64#64) outWs1 ⋆
      bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R) m1 := by
    rw [← hpwsArr]; exact sep_cast hm1 (by fperm)
  have hm1P : (array64 probPtr pws ⋆ (array64 (workPtr + 64#64) outWs1 ⋆
      (array64 workPtr hdrWs ⋆ bytes shfPtr sb ⋆
       bytes (workPtr + BitVec.ofNat 64 (64 + pb.length)) (wb.drop (64 + pb.length)) ⋆ R))) m1 :=
    sep_cast hm1 (by fperm)
  refine vp_s5_slice_wp hn2 hnM hp1 hpM hnp hpLenGe5 hm1P
    (wp_err_prob hworkNe hworkAl hwl hfit hhdrL (by omega) hwb60 hm1Err hQ) ?_
  intro offLpBV hoffLpEq htailLp htailLn htailRho htailBox
  have hLenPos : 0 < ngBV.toNat →
      (8 + npBV.toNat + nBV.toNat) + 5 * pBV.toNat + bwenAlign8 ((ngBV.toNat + 1) * 4) / 8 +
        bwenAlign8 (ngBV.toNat * 4) / 8 + ngBV.toNat ≤ pws.length := fun hpos => by
    rw [hszEq, ite_eq_left hpos] at hpwsL
    unfold bwenWireHdrBytes at hpwsL
    have h1 := bwenAlign8_div8_mul8 ((ngBV.toNat + 1) * 4)
    have h2 := bwenAlign8_div8_mul8 (ngBV.toNat * 4)
    omega
  refine vp_s6_slice_wp hp1 hpM hng hoffLpEq (by omega) hLenPos hm1P
    (wp_err_prob hworkNe hworkAl hwl hfit hhdrL (by omega) hwb60 hm1Err hQ)
    (wp_err_prob hworkNe hworkAl hwl hfit hhdrL (by omega) hwb60 hm1Err hQ) ?_
  intro htailGrp
  refine vp_s7_slice_wp (plen := plen) hoffLpEq (by rw [hpl, hpLenEq, ← hpwsL]) (by omega)
    (by omega) hout1L hm1 ?_
  intro outWs2 m2 hout2L hm2 htk2 htailCopy
  have hxCopy2 : ∀ k < npBV.toNat,
      f64IsFinite (pws.getD (8 + k) 0#64) = true ∧
      outWs2.getD (8 + k) 0#64 = pws.getD (8 + k) 0#64 := fun k hk => by
    have h1 := congrArg (fun l => l.getD (8 + k) 0#64) htk2
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega : 8 + k < 8 + npBV.toNat + nBV.toNat)] at h1
    have h2 : outWs2.getD (8 + k) 0#64 = outWs1.getD (8 + k) 0#64 := by
      simpa only [List.getD_eq_getElem?_getD] using h1
    rw [h2]; exact hxCopy k hk
  exact vp_s8_wp hApplyVec hworkNe hworkAl hpl hwl hfit hwb60 hpwsB hswsB
    hn2 hnM hp1 hpM hng hnp hpwsL hpLenEq hhdrL hout2L
    hmagP hverP hnP hpP hngP hflP htotP hsw4 hs0 hs1v hs1m hdecM hmBV hs2 hs3
    hdHatF hdMaxF hdMax0 hdMax4 hdAbs hxCopy2
    htailLp htailLn htailRho htailBox
    (by
      rw [show 8 + npBV.toNat + nBV.toNat +
          pBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat + pBV.toNat =
        8 + npBV.toNat + nBV.toNat + 5 * pBV.toNat by omega]
      exact htailGrp)
    htailCopy
    (sep_cast hm2 (by fperm)) hQ

/-- Segment certificate for all `3` functions of `bwen_varpro_shift_apply.h`. -/
public theorem varProShiftCert : SegCert iv64Specs varProShiftFns varProShiftSpecs := by
  intro Γ hIv hSat
  has_spec hAddLo : "f64_add_lo", f64AddLoSpec from hIv in iv64Specs
  has_spec hAddHi : "f64_add_hi", f64AddHiSpec from hIv in iv64Specs
  has_spec hSubLo : "f64_sub_lo", f64SubLoSpec from hIv in iv64Specs
  has_spec hSubHi : "f64_sub_hi", f64SubHiSpec from hIv in iv64Specs
  has_spec hMulLo : "f64_mul_lo", f64MulLoSpec from hIv in iv64Specs
  has_spec hMulHi : "f64_mul_hi", f64MulHiSpec from hIv in iv64Specs
  has_spec hWts : "bwen_shf_weights", bwenShfWeightsSpec from hSat in varProShiftSpecs
  has_spec hApp : "bwen_shf_apply_vec", bwenShfApplyVecSpec from hSat in varProShiftSpecs
  exact
    ⟨SpecEntry.Impl.of (bwen_shf_weights_wp (Γ := Γ) hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi),
     SpecEntry.Impl.of (bwen_shf_apply_vec_wp (Γ := Γ) hAddLo hAddHi hSubLo hSubHi hMulLo hMulHi
       hWts),
     SpecEntry.Impl.of (bwen_varpro_shift_apply_bytes_wp (Γ := Γ) hApp),
     trivial⟩

/-- Complete `21`-function `TableImpl` for `Src.Spectral.VarProShift.bwenVarProShiftMod`. -/
public theorem bwenVarProShiftTableImpl (Γ : Env) (hSat : Γ.Sat bwenVarProShiftSpecs) :
    TableImpl Γ bwenVarProShiftMod.fns bwenVarProShiftSpecs := by
  have h1 := iv64Cert Γ (Env.Sat.nil Γ) hSat.left
  have h2 := varProShiftCert Γ hSat.left hSat.right
  rw [bwenVarProShiftFns_eq]
  exact TableImpl.append_sigs h1 iv64Specs_sigs h2

/-- **Closed `21`-Function Module Correctness (`<= std3`, `0` sorry):**
Every function in `bwenVarProShiftMod` (`18` `iv64.h` + `3` `bwen_varpro_shift_apply.h` fns)
satisfies its canonical contract in `bwenVarProShiftEnv`. -/
public theorem bwenVarProShiftModule_ok :
    ModuleOk bwenVarProShiftEnv Src.Spectral.VarProShift.bwenVarProShiftMod :=
  ModuleOk.ofCanonicalTrie bwenVarProShiftMod_checkAcyclicTrie bwenVarProShiftMod_allWf
    bwenVarProShiftSpecs_names bwenVarProShiftTableImpl

#assert_std3 bwen_varpro_shift_apply_bytes_wp
#assert_std3 bwenVarProShiftTableImpl
#assert_std3 bwenVarProShiftModule_ok

end LeanQbe.T.Examples.NumOpt.Proofs.Spectral.VarProShift.Entry
