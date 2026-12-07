/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.ConeSat.cec_init_kitten
public import LeanQbe.T.Examples.Kissat.Spec.Internal.kissat_init_workspace
public import LeanQbe.T.Examples.Kissat.Spec.Kitten.kitten_max_vars
public import LeanQbe.T.Examples.Cec.Src.ConeSat
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Examples.Cec.Proofs.Common.Ctx
import LeanQbe.T.Examples.Cec.Proofs.Common.Arena
import LeanQbe.T.Examples.Cec.Proofs.ConeSat.KittenBridge
import LeanQbe.T.Examples.Kissat.Proofs.Kitten.Basic
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# WP Soundness Proof for `cec_init_kitten` (`Cec.Proofs.ConeSat.cec_init_kitten`)

Proves `cec_init_kitten_wp` (`Γ`-parametric `Func.wp` soundness for `cec_init_kitten`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Proofs.ConeSat

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofKit
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Internal
open LeanQbe.T.Examples.Kissat.Spec.Kitten
open LeanQbe.T.Examples.Kissat.Proofs.Kitten
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.ConeSat
open LeanQbe.T.Examples.Cec.Src.ConeSat
open LeanQbe.T.Examples.Cec.Proofs.Common

/-! ## Sub-expression extraction & helpers -/

c0_subexpr! initKittenPostWsExpr from cec_init_kitten_body at
  [ letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 2, jnzF
  , letSkip 1, loadSkip 1
  , letSkip 3, storeSkip 1
  , letSkip 3, storeSkip 1
  , letSkip 3, storeSkip 1
  , letSkip 3, storeSkip 1
  , letSkip 3, storeSkip 1
  , letSkip 3, storeSkip 1
  , letSkip 3, storeSkip 1
  , letSkip 3, storeSkip 1
  , letSkip 3, storeSkip 1
  , letSkip 3, storeSkip 1
  , letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, letSkip 1, loadSkip 1
  , callSkip 1 ]

private def kInitCnf10 : List UInt8 :=
  [112, 32, 99, 110, 102, 32, 49, 32, 48, 10]

private theorem kInitCnf10_len : kInitCnf10.length = 10 := rfl

private theorem list_set_10_cnf_aux (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : BitVec 8) :
    (((((((((([a0, a1, a2, a3, a4, a5, a6, a7, a8, a9].set 0 112#8).set 1
      32#8).set 2 99#8).set 3 110#8).set 4 102#8).set 5 32#8).set 6 49#8).set 7
      32#8).set 8 48#8).set 9 10#8) = kInitCnf10.map UInt8.toBitVec := rfl

private theorem list_set_10_cnf (xs : List (BitVec 8)) (hlen : xs.length = 10) :
    ((((((((((xs.set 0 112#8).set 1 32#8).set 2 99#8).set 3 110#8).set 4 102#8).set 5
      32#8).set 6 49#8).set 7 32#8).set 8 48#8).set 9 10#8) =
      kInitCnf10.map UInt8.toBitVec := by
  match xs, hlen with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9], _ =>
    exact list_set_10_cnf_aux x0 x1 x2 x3 x4 x5 x6 x7 x8 x9

private theorem finish_init_kitten_fail (Q : Post [Ty.bool])
    (cxPtr : Val i64) (s : CecCtxState) (dimBs' : List UInt8) (R : Mem 64 → Prop)
    (m_ret : Mem 64)
    (hdim_len : dimBs'.length = s.dimacs_cap.toNat)
    (hm_ret : (Eq ((((toCecCtx s).set_kitten_ok 0#32).set_kitten_max_v 0#32).toBytes.At cxPtr) ⋆
      (bytesMem s.dimacs_buf dimBs' ⋆
        cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆ R)) m_ret)
    (hQ : ∀ (ok : Bool) (s' : CecCtxState) (dimBs'' : List UInt8) (m' : Mem 64),
      s' = { s with kissat_hdr := s'.kissat_hdr, kitten_ok := s'.kitten_ok,
                    kitten_max_v := s'.kitten_max_v } →
      dimBs''.length = s.dimacs_cap.toNat →
      (cecCtxMem cxPtr s' ⋆ bytesMem s.dimacs_buf dimBs'' ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s'.kitten_ok != 0#32) s'.kissat_hdr s'.kitten_max_v.toNat ⋆ R) m' →
      (ok = true → s'.kitten_ok = 1#32 ∧ 0 < s'.kitten_max_v.toNat) →
      (ok = false → s'.kitten_ok = 0#32 ∧ s'.kitten_max_v = 0#32) →
      Q (ok, ()) m') :
    Q (false, ()) m_ret := by
  let s' : CecCtxState := { s with kitten_ok := 0#32, kitten_max_v := 0#32 }
  have hs'_eq : s' =
      { s with kissat_hdr := s'.kissat_hdr, kitten_ok := s'.kitten_ok,
               kitten_max_v := s'.kitten_max_v } := rfl
  have hm_out : (cecCtxMem cxPtr s' ⋆ bytesMem s.dimacs_buf dimBs' ⋆
      cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
        (s'.kitten_ok != 0#32) s'.kissat_hdr s'.kitten_max_v.toNat ⋆ R) m_ret := by
    unfold cecSubWorkMem
    rw [show (s'.kitten_ok != 0#32) = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, cecCtxMem_eq_At]
    simpa only [s', toCecCtx_set_kitten_ok, toCecCtx_set_kitten_max_v, ← sep_assoc]
      using hm_ret
  exact hQ false s' dimBs' m_ret hs'_eq hdim_len hm_out
    (fun h => False.elim (Bool.noConfusion h)) (fun _ => ⟨rfl, rfl⟩)

private theorem wp_init_kitten_postWs (Γ : Env)
    (hMaxVars : Γ.Has "kitten_max_vars" kittenMaxVarsSpec)
    (Q : Post [Ty.bool]) (X : XPost)
    (cxPtr : Val i64) (s : CecCtxState) (dimBs : List UInt8) (R : Mem 64 → Prop)
    (hdrExt : List (BitVec 64)) (h : FullHdr) (j : Nat) (rest : List UInt8) (m : Mem 64)
    (hmin_le : cecKittenMinAvailNat ≤ s.work_end.toNat - s.sub_work.toNat)
    (hsub_fit : s.work_end.toNat - s.sub_work.toNat ≤ 2 ^ 64)
    (hsub_bound : s.sub_work.toNat + (s.work_end.toNat - s.sub_work.toNat) < 2 ^ 64)
    (hsub_toNat : (s.work_end - s.sub_work).toNat = s.work_end.toNat - s.sub_work.toNat)
    (hdim1 : (kInitCnf10 ++ dimBs.drop 10).length = s.dimacs_cap.toNat)
    (hext : hdrExt.length = 288)
    (hiwhok : InitWorkspaceHdrOk h (s.sub_work + 2304#64)
      ((s.work_end - s.sub_work).toNat - 2304) s.dimacs_buf kInitCnf10 j rest 1000000#64)
    (hm : (bytes s.dimacs_buf kInitCnf10 ⋆
      (array64 s.sub_work hdrExt ⋆ Eq (h.At (s.sub_work + 2304#64)) ⋆
        region ((s.sub_work + 2304#64) + 1152#64)
          ((s.work_end - s.sub_work).toNat - 3456) ⋆
        (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆
          bytesMem (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆ R))) m)
    (hQ : ∀ (ok : Bool) (s' : CecCtxState) (dimBs' : List UInt8) (m' : Mem 64),
      s' = { s with kissat_hdr := s'.kissat_hdr, kitten_ok := s'.kitten_ok,
                    kitten_max_v := s'.kitten_max_v } →
      dimBs'.length = s.dimacs_cap.toNat →
      (cecCtxMem cxPtr s' ⋆ bytesMem s.dimacs_buf dimBs' ⋆
        cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
          (s'.kitten_ok != 0#32) s'.kissat_hdr s'.kitten_max_v.toNat ⋆ R) m' →
      (ok = true → s'.kitten_ok = 1#32 ∧ 0 < s'.kitten_max_v.toNat) →
      (ok = false → s'.kitten_ok = 0#32 ∧ s'.kitten_max_v = 0#32) →
      Q (ok, ()) m') :
    wp Γ Q X (initKittenPostWsExpr cxPtr (s.sub_work + 2304#64)) m := by
  have hne0 : s.sub_work + 2304#64 ≠ 0#64 := by
    have hlt := hsub_bound
    have hc : cecKittenMinAvailNat = 524288 := rfl
    wnf_omega
  have h_hdr_slice :
      bytes (s.sub_work + 2304#64) h.toBytes =
        (bytes ((s.sub_work + 2304#64) + 928#64) (Int.toBytes 8 h.scratch_cap.toInt) ⋆
          (bytes (s.sub_work + 2304#64) (h.toBytes.take 928) ⋆
            bytes ((s.sub_work + 2304#64) + 936#64) (h.toBytes.drop 936))) := by
    have hs := FC.bytes_slice (s.sub_work + 2304#64) h.toBytes 928 8
      (by rw [h.toBytes_length]; omega) (by rw [h.toBytes_length]; omega)
    rw [h.slice_scratch_cap] at hs
    exact hs
  have hm_scr :
      (bytes ((s.sub_work + 2304#64) + 928#64) (Int.toBytes 8 h.scratch_cap.toInt) ⋆
        bytes (s.sub_work + 2304#64) (h.toBytes.take 928) ⋆
        bytes ((s.sub_work + 2304#64) + 936#64) (h.toBytes.drop 936) ⋆
        bytes s.dimacs_buf kInitCnf10 ⋆ array64 s.sub_work hdrExt ⋆
        region ((s.sub_work + 2304#64) + 1152#64)
          ((s.work_end - s.sub_work).toNat - 3456) ⋆
        Eq ((toCecCtx s).toBytes.At cxPtr) ⋆
        bytesMem (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆ R) m := by
    have hm_hdr : (bytes (s.sub_work + 2304#64) h.toBytes ⋆
        (bytes s.dimacs_buf kInitCnf10 ⋆ array64 s.sub_work hdrExt ⋆
          region ((s.sub_work + 2304#64) + 1152#64)
            ((s.work_end - s.sub_work).toNat - 3456) ⋆
          Eq ((toCecCtx s).toBytes.At cxPtr) ⋆
          bytesMem (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆ R)) m := by
      framecalc using hm
    rw [h_hdr_slice] at hm_hdr
    framecalc using hm_hdr
  have hm_unslice : ∀ {P : Mem 64 → Prop} {x},
      (bytes ((s.sub_work + 2304#64) + 928#64) (Int.toBytes 8 h.scratch_cap.toInt) ⋆
        bytes (s.sub_work + 2304#64) (h.toBytes.take 928) ⋆
        bytes ((s.sub_work + 2304#64) + 936#64) (h.toBytes.drop 936) ⋆
        bytes s.dimacs_buf kInitCnf10 ⋆ array64 s.sub_work hdrExt ⋆
        region ((s.sub_work + 2304#64) + 1152#64)
          ((s.work_end - s.sub_work).toNat - 3456) ⋆
        P ⋆ bytesMem (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆ R) x →
      ((array64 s.sub_work hdrExt ⋆ Eq (h.At (s.sub_work + 2304#64)) ⋆
          region ((s.sub_work + 2304#64) + 1152#64)
            ((s.work_end.toNat - s.sub_work.toNat) - 3456)) ⋆
        (bytesMem s.dimacs_buf (kInitCnf10 ++ dimBs.drop 10) ⋆ P ⋆ R)) x := by
    intro P x hx
    have hx_hdr : (bytes (s.sub_work + 2304#64) h.toBytes ⋆
        bytes s.dimacs_buf kInitCnf10 ⋆ array64 s.sub_work hdrExt ⋆
        region ((s.sub_work + 2304#64) + 1152#64)
          ((s.work_end - s.sub_work).toNat - 3456) ⋆
        P ⋆ bytesMem (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆ R) x := by
      rw [h_hdr_slice]
      framecalc using hx
    have hx_hdr' : (Eq (h.At (s.sub_work + 2304#64)) ⋆
        bytes s.dimacs_buf kInitCnf10 ⋆ array64 s.sub_work hdrExt ⋆
        region ((s.sub_work + 2304#64) + 1152#64)
          ((s.work_end - s.sub_work).toNat - 3456) ⋆
        P ⋆ bytesMem (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆ R) x := hx_hdr
    have hx_b : (bytes s.dimacs_buf kInitCnf10 ⋆
        (array64 s.sub_work hdrExt ⋆ Eq (h.At (s.sub_work + 2304#64)) ⋆
          region ((s.sub_work + 2304#64) + 1152#64)
            ((s.work_end - s.sub_work).toNat - 3456) ⋆
          P ⋆ bytesMem (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆ R)) x := by
      framecalc using hx_hdr'
    have hx_a := bytes_to_bytesMem_frame (by decide : kInitCnf10.length ≤ 2 ^ 64) hx_b
    rw [hsub_toNat] at hx_a
    have hx_c : ((bytesMem s.dimacs_buf kInitCnf10 ⋆
        bytesMem (s.dimacs_buf + 10#64) (dimBs.drop 10)) ⋆
        ((array64 s.sub_work hdrExt ⋆ Eq (h.At (s.sub_work + 2304#64)) ⋆
            region ((s.sub_work + 2304#64) + 1152#64)
              ((s.work_end.toNat - s.sub_work.toNat) - 3456)) ⋆ P ⋆ R)) x := by
      framecalc using hx_a
    have hj := bytesMem_join (a := s.dimacs_buf) (p := s.dimacs_buf + 10#64)
      (xs := kInitCnf10) (ys := dimBs.drop 10) rfl
    rw [hj] at hx_c
    framecalc using hx_c
  clear hm
  unfold initKittenPostWsExpr
  sym =>
    fstep
    tactic =>
      rw [show (s.sub_work + 2304#64 == (0 : Val i64)) = false from by simp [hne0], wp_jnz]
      simp only [Arg.val, Bool.false_eq_true, false_implies, true_implies, true_and]
      sym =>
        fsteps
        fcall! hMaxVars
        fsteps
        · tactic =>
            rename_i m_ret hm_ret
            have hm_sw := hm_unslice
              (P := Eq ((((toCecCtx s).set_kitten_ok 0#32).set_kitten_max_v 0#32).toBytes.At cxPtr))
              (x := m_ret) (by framecalc using hm_ret)
            have hm_raw := initWorkspace_to_cecSubWorkRaw
              (by have : cecKittenMinAvailNat = 524288 := rfl; omega)
              hsub_fit rfl hext hm_sw
            exact finish_init_kitten_fail Q cxPtr s (kInitCnf10 ++ dimBs.drop 10) R m_ret
              hdim1 (by framecalc using hm_raw) hQ
        · tactic =>
            rename_i m_ret hm_ret
            have hmv_pos : 0 < kittenMaxVars h.scratch_cap.toNat := by
              apply Nat.pos_of_ne_zero
              intro h0
              exact ‹¬BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat) = 0›
                (by rw [h0]; rfl)
            have hmv_bd := kittenMaxVars_pos_bounds hmv_pos
            have hkhdr : KittenHdrOk h (s.sub_work + 2304#64)
                (s.work_end.toNat - s.sub_work.toNat - 2304)
                (kittenMaxVars h.scratch_cap.toNat) := by
              rw [← hsub_toNat]
              exact initWorkspaceHdrOk_to_kittenHdrOk hiwhok hmv_pos
            have hceck := cecKittenHdrOk_iff_kittenHdrOk.mpr hkhdr
            have hm_sw := hm_unslice
              (P := Eq (((((toCecCtx s).set_kissat_hdr (s.sub_work + 2304#64)).set_kitten_max_v
                (BitVec.setWidth 32
                  (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)))).set_kitten_ok
                1#32).toBytes.At cxPtr))
              (x := m_ret) (by framecalc using hm_ret)
            let mv32 : BitVec 32 := BitVec.ofNat 32 (kittenMaxVars h.scratch_cap.toNat)
            have hmv32_toNat : mv32.toNat = kittenMaxVars h.scratch_cap.toNat := by
              have hbd := hmv_bd.2
              dsimp only [mv32]
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            let s' : CecCtxState :=
              { s with kissat_hdr := s.sub_work + 2304#64, kitten_max_v := mv32,
                       kitten_ok := 1#32 }
            have hs'_eq : s' =
                { s with kissat_hdr := s'.kissat_hdr, kitten_ok := s'.kitten_ok,
                         kitten_max_v := s'.kitten_max_v } := rfl
            have hsw : BitVec.setWidth 32
                (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)) = mv32 := by
              dsimp only [mv32]; wnf_omega
            have hm_k : (cecKittenMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
                  (s.sub_work + 2304#64) (kittenMaxVars h.scratch_cap.toNat) ⋆
                (bytesMem s.dimacs_buf (kInitCnf10 ++ dimBs.drop 10) ⋆
                  Eq ((toCecCtx s').toBytes.At cxPtr) ⋆ R)) m_ret := by
              have h0 := sep_mono (fun _ hx => cecKittenMem_rebuild hmin_le rfl
                hsub_bound hext hceck hx) hm_sw
              have hcx : ((((toCecCtx s).set_kissat_hdr (s.sub_work + 2304#64)).set_kitten_max_v
                  (BitVec.setWidth 32
                    (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)))).set_kitten_ok
                  1#32) = toCecCtx s' := by
                rw [hsw]
                simp only [s', toCecCtx_set_kissat_hdr, toCecCtx_set_kitten_max_v,
                  toCecCtx_set_kitten_ok]
              rw [hcx] at h0
              exact h0
            have hm3_ret : (cecCtxMem cxPtr s' ⋆
                bytesMem s.dimacs_buf (kInitCnf10 ++ dimBs.drop 10) ⋆
                cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
                  (s'.kitten_ok != 0#32) s'.kissat_hdr s'.kitten_max_v.toNat ⋆ R) m_ret := by
              unfold cecSubWorkMem
              rw [show (s'.kitten_ok != 0#32) = true from rfl]
              simp only [↓reduceIte, cecCtxMem_eq_At]
              rw [show s'.kitten_max_v.toNat =
                  kittenMaxVars h.scratch_cap.toNat from hmv32_toNat]
              change (Eq ((toCecCtx s').toBytes.At cxPtr) ⋆ _ ⋆ _ ⋆ R) m_ret
              framecalc using hm_k
            exact hQ true s' (kInitCnf10 ++ dimBs.drop 10) m_ret hs'_eq hdim1 hm3_ret
              (fun _ => ⟨rfl, by rw [hmv32_toNat]; exact hmv_pos⟩)
              (fun h => False.elim (Bool.noConfusion h))

/-! ## `cec_init_kitten_wp` -/

/-- WP soundness proof for `cec_init_kitten` against `cecInitKittenSpec`. -/
public theorem cec_init_kitten_wp (Γ : Env)
    (hInitWs : Γ.Has "kissat_init_workspace" kissatInitWorkspaceSpec)
    (hMaxVars : Γ.Has "kitten_max_vars" kittenMaxVarsSpec) :
    ∀ xs m Q X, cecInitKittenSpec xs m Q X → Func.wp Γ cec_init_kitten_body xs m Q X := by
  rintro ⟨cxPtr, ⟨⟩⟩ m Q X
    ⟨s, dimBs, R, hdim_lo, hdim_fit, hdim_len, hsubw_le, hkok0, hm, hQ⟩
  let Rctx : Mem 64 → Prop :=
    bytesMem s.dimacs_buf dimBs ⋆
    cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆ R
  have hm_at : (Eq ((toCecCtx s).At cxPtr) ⋆ Rctx) m := by
    rw [cecCtxMem_eq_At] at hm
    dsimp only [Rctx]
    framecalc using hm
  have hsub_toNat : (s.work_end - s.sub_work).toNat = s.work_end.toNat - s.sub_work.toNat := by
    rw [BitVec.toNat_sub]; have := s.work_end.isLt; omega
  have hsub_fit : (s.work_end.toNat - s.sub_work.toNat) ≤ 2 ^ 64 := by
    have := s.work_end.isLt; omega
  have hsub_bound : s.sub_work.toNat + (s.work_end.toNat - s.sub_work.toNat) < 2 ^ 64 := by
    have := s.work_end.isLt; omega
  unfold Func.wp cec_init_kitten_body
  sym =>
    fsteps
    · tactic =>
        rename_i m_1 hm_1
        exact finish_init_kitten_fail Q cxPtr s dimBs R m_1 hdim_len
          (by simpa only [Rctx, ← sep_assoc] using hm_1) hQ
    · tactic =>
        have hmin_le : cecKittenMinAvailNat ≤ s.work_end.toNat - s.sub_work.toNat := by
          have hc : (524288#64 : BitVec 64).toNat = 524288 := rfl
          have hcm : cecKittenMinAvailNat = 524288 := rfl
          bv_omega
        have hm_split : (Eq ((toCecCtx s).At cxPtr) ⋆
            array (t := i8) s.dimacs_buf ((dimBs.take 10).map UInt8.toBitVec) ⋆
            (bytesMem (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆
              cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆ R)) m := by
          have hsp := bytesMem_split s.dimacs_buf dimBs (by omega : 10 ≤ dimBs.length)
          rw [cecCtxMem_eq_At, hsp] at hm
          rw [show bytesMem s.dimacs_buf (dimBs.take 10) =
              array (t := i8) s.dimacs_buf ((dimBs.take 10).map UInt8.toBitVec) from rfl] at hm
          framecalc using hm
        have htake_len : ((dimBs.take 10).map UInt8.toBitVec).length = 10 := by
          simp [List.length_take, Nat.min_eq_left (by omega : 10 ≤ dimBs.length)]
        clear hm hm_at Rctx
        sym =>
          fsteps
          tactic =>
            rename_i hm1
            subst_vars
            have hset_eq := list_set_10_cnf ((dimBs.take 10).map UInt8.toBitVec) htake_len
            rw [show (9 / 1 : Nat) = 9 from rfl, show (8 / 1 : Nat) = 8 from rfl,
              show (7 / 1 : Nat) = 7 from rfl, show (6 / 1 : Nat) = 6 from rfl,
              show (5 / 1 : Nat) = 5 from rfl, show (4 / 1 : Nat) = 4 from rfl,
              show (3 / 1 : Nat) = 3 from rfl, show (2 / 1 : Nat) = 2 from rfl,
              show (1 / 1 : Nat) = 1 from rfl, show (0 / 1 : Nat) = 0 from rfl,
              hset_eq, show array (t := i8) s.dimacs_buf (kInitCnf10.map UInt8.toBitVec) =
                bytesMem s.dimacs_buf kInitCnf10 from rfl] at hm1
            let dimBs1 : List UInt8 := kInitCnf10 ++ dimBs.drop 10
            have hdimBs1_len : dimBs1.length = s.dimacs_cap.toNat := by
              simp [dimBs1, kInitCnf10_len]; omega
            clear hm_split
            let R_ws : Mem 64 → Prop :=
              Eq ((toCecCtx s).toBytes.At cxPtr) ⋆
                bytesMem (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆ R
            apply wp_call_of_spec
            apply hInitWs
            dsimp only [kissatInitWorkspaceSpec, vals, Arg.val]
            refine ⟨kInitCnf10, R_ws,
              by rw [kInitCnf10_len]; rfl,
              by rw [kInitCnf10_len]; omega, by rw [hsub_toNat]; exact hsub_bound, ?_, ?_, ?_⟩
            · rw [hsub_toNat, sep_assoc]
              apply sep_mono_r
                (Q := cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆ R_ws)
                (fun _ hx => sep_mono (P := cecSubWorkRaw s.sub_work
                  (s.work_end.toNat - s.sub_work.toNat))
                (fun _ hr => cecSubWorkRaw_to_region hsub_fit hr) hx)
              apply bytesMem_to_bytes_frame (by decide : kInitCnf10.length ≤ 2 ^ 64)
              dsimp only [R_ws]
              framecalc using hm1
            · intro m2 hm2 _
              have hm2_raw : (Eq ((toCecCtx s).At cxPtr) ⋆
                  (bytesMem s.dimacs_buf dimBs1 ⋆
                    cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆ R)) m2 := by
                rw [sep_assoc, hsub_toNat] at hm2
                have h2a := bytes_to_bytesMem_frame (a := s.dimacs_buf) (bs := kInitCnf10)
                  (by rw [kInitCnf10_len]; omega) hm2
                have h2b : (bytesMem s.dimacs_buf kInitCnf10 ⋆
                    (cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆ R_ws)) m2 :=
                  sep_mono_r (fun _ hx => sep_mono (fun _ hr =>
                    region_to_cecSubWorkRaw hsub_fit hr) hx) h2a
                have h2c : ((bytesMem s.dimacs_buf kInitCnf10 ⋆
                    bytesMem (s.dimacs_buf + 10#64) (dimBs.drop 10)) ⋆
                    (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆
                      cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆ R)) m2 := by
                  dsimp only [R_ws] at h2b
                  framecalc using h2b
                have hj := bytesMem_join (a := s.dimacs_buf) (p := s.dimacs_buf + 10#64)
                  (xs := kInitCnf10) (ys := dimBs.drop 10) rfl
                rw [hj] at h2c
                framecalc using h2c
              clear hm2
              sym =>
                fsteps
                tactic =>
                  rename_i m_ret hm_ret
                  exact finish_init_kitten_fail Q cxPtr s dimBs1 R m_ret hdimBs1_len
                    (by simpa only [← sep_assoc] using hm_ret) hQ
            · intro h hdrExt j rest m2 h3456 hext hiwhok hm2
              have hm2_post : (bytes s.dimacs_buf kInitCnf10 ⋆
                  (array64 s.sub_work hdrExt ⋆ Eq (h.At (s.sub_work + 2304#64)) ⋆
                    region ((s.sub_work + 2304#64) + 1152#64)
                      ((s.work_end - s.sub_work).toNat - 3456) ⋆
                    (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆
                      bytesMem (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆ R))) m2 := by
                dsimp only [R_ws] at hm2
                framecalc using hm2
              exact wp_init_kitten_postWs Γ hMaxVars Q X cxPtr s dimBs R hdrExt h j rest m2
                hmin_le hsub_fit hsub_bound hsub_toNat hdimBs1_len
                hext hiwhok hm2_post hQ

end LeanQbe.T.Examples.Cec.Proofs.ConeSat