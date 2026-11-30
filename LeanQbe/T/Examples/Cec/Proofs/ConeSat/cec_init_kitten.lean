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
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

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

/-! ## Helpers -/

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
    exact sep_cast hm (by dsimp only [Rctx]; ac_rfl)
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
        rename_i m_ret hm_ret
        let s' : CecCtxState := { s with kitten_ok := 0#32, kitten_max_v := 0#32 }
        have hs'_eq : s' =
            { s with kissat_hdr := s'.kissat_hdr, kitten_ok := s'.kitten_ok,
                     kitten_max_v := s'.kitten_max_v } := rfl
        have hm1_ret : (cecCtxMem cxPtr s' ⋆ bytesMem s.dimacs_buf dimBs ⋆
            cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
              (s'.kitten_ok != 0#32) s'.kissat_hdr s'.kitten_max_v.toNat ⋆ R) m_ret := by
          unfold cecSubWorkMem
          rw [show (s'.kitten_ok != 0#32) = false from rfl]
          simp only [Bool.false_eq_true, ↓reduceIte, cecCtxMem_eq_At]
          have hm1_a : (Eq ((toCecCtx s').At cxPtr) ⋆ Rctx) m_ret := by
            simpa [s', toCecCtx_set_kitten_ok, toCecCtx_set_kitten_max_v] using hm_ret
          exact sep_cast hm1_a (by dsimp only [Rctx]; ac_rfl)
        exact hQ false s' dimBs m_ret hs'_eq hdim_len hm1_ret
          (fun h => False.elim (Bool.noConfusion h)) (fun _ => ⟨rfl, rfl⟩)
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
          exact sep_cast hm (by unfold bytesMem; ac_rfl)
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
              hset_eq] at hm1
            have h1 := sep_cast hm1 (by unfold bytesMem; ac_rfl :
              (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆
                (array (t := i8) s.dimacs_buf (kInitCnf10.map UInt8.toBitVec) ⋆
                  (bytesMem (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆
                    (cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆ R)))) =
              (bytesMem s.dimacs_buf kInitCnf10 ⋆
                (cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆
                  (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆
                    bytesMem (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆ R))))
            have h2 := bytesMem_to_bytes_frame (by decide : kInitCnf10.length ≤ 2 ^ 64) h1
            let dimBs1 : List UInt8 := kInitCnf10 ++ dimBs.drop 10
            have hdimBs1_len : dimBs1.length = s.dimacs_cap.toNat := by
              simp [dimBs1, kInitCnf10_len]; omega
            clear hm1 hm_split
            let R_ws : Mem 64 → Prop :=
              Eq ((toCecCtx s).toBytes.At cxPtr) ⋆
                bytesMem (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆ R
            c0_call hInitWs
            dsimp only [vals, Arg.val]
            refine ⟨kInitCnf10, R_ws,
              by rw [kInitCnf10_len]; rfl,
              by rw [kInitCnf10_len]; omega, by rw [hsub_toNat]; exact hsub_bound, ?_, ?_, ?_⟩
            · have h2_reg : (bytes s.dimacs_buf kInitCnf10 ⋆
                  (region s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆ R_ws)) _ :=
                sep_mono_r (fun _ hx => sep_mono (fun _ hr =>
                  cecSubWorkRaw_to_region hsub_fit hr) hx) h2
              rw [hsub_toNat]
              exact sep_cast h2_reg (by rw [← sep_assoc])
            · intro m2 hm2 _
              have hm2_raw : (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆
                  bytesMem s.dimacs_buf dimBs1 ⋆
                  cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆ R) m2 := by
                rw [sep_assoc, hsub_toNat] at hm2
                have h2a := bytes_to_bytesMem_frame (a := s.dimacs_buf) (bs := kInitCnf10)
                  (by rw [kInitCnf10_len]; omega) hm2
                have h2b : (bytesMem s.dimacs_buf kInitCnf10 ⋆
                    (cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆ R_ws)) m2 :=
                  sep_mono_r (fun _ hx => sep_mono (fun _ hr =>
                    region_to_cecSubWorkRaw hsub_fit hr) hx) h2a
                have h2c : (bytesMem s.dimacs_buf kInitCnf10 ⋆
                    bytesMem (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆
                    (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆
                      cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆ R)) m2 :=
                  sep_cast h2b (by dsimp only [R_ws]; ac_rfl)
                have hj := bytesMem_join (a := s.dimacs_buf) (p := s.dimacs_buf + 10#64)
                  (xs := kInitCnf10) (ys := dimBs.drop 10) rfl
                rw [← sep_assoc, hj] at h2c
                exact sep_cast h2c (by ac_rfl)
              clear hm2
              sym =>
                fsteps
                tactic =>
                  rename_i m_ret hm_ret
                  let s' : CecCtxState := { s with kitten_ok := 0#32, kitten_max_v := 0#32 }
                  have hs'_eq : s' =
                      { s with kissat_hdr := s'.kissat_hdr, kitten_ok := s'.kitten_ok,
                               kitten_max_v := s'.kitten_max_v } := rfl
                  have hm3_ret : (cecCtxMem cxPtr s' ⋆ bytesMem s.dimacs_buf dimBs1 ⋆
                      cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
                        (s'.kitten_ok != 0#32) s'.kissat_hdr s'.kitten_max_v.toNat ⋆ R) m_ret := by
                    unfold cecSubWorkMem
                    rw [show (s'.kitten_ok != 0#32) = false from rfl]
                    simp only [Bool.false_eq_true, ↓reduceIte, cecCtxMem_eq_At]
                    have hm3_a : (Eq ((toCecCtx s').toBytes.At cxPtr) ⋆
                        bytesMem s.dimacs_buf dimBs1 ⋆
                        cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆ R)
                        m_ret := by
                      simpa only [s', toCecCtx_set_kitten_ok, toCecCtx_set_kitten_max_v,
                        ← sep_assoc] using hm_ret
                    exact hm3_a
                  exact hQ false s' dimBs1 m_ret hs'_eq hdimBs1_len hm3_ret
                    (fun h => False.elim (Bool.noConfusion h)) (fun _ => ⟨rfl, rfl⟩)
            · intro h hdrExt j rest m2 _hp h3456 hext hiwhok hm2
              have hne0 : s.sub_work + 2304#64 ≠ 0#64 := by
                have hlt : s.sub_work.toNat + (s.work_end.toNat - s.sub_work.toNat) < 2 ^ 64 :=
                  hsub_bound
                have hc : cecKittenMinAvailNat = 524288 := rfl
                intro h0
                have hnat := congrArg BitVec.toNat h0
                rw [BitVec.toNat_add, show (2304#64 : BitVec 64).toNat = 2304 from rfl,
                  Nat.mod_eq_of_lt (by omega), show (0#64 : BitVec 64).toNat = 0 from rfl] at hnat
                omega
              let R_hdr : Mem 64 → Prop :=
                (bytes s.dimacs_buf kInitCnf10 ⋆ array64 s.sub_work hdrExt) ⋆
                (region ((s.sub_work + 2304#64) + 1152#64)
                  ((s.work_end - s.sub_work).toNat - 3456) ⋆ R_ws)
              have hm2_hdr : (Eq (h.At (s.sub_work + 2304#64)) ⋆ R_hdr) m2 := by
                dsimp only [R_hdr]
                dsimp only [_hp] at hm2
                exact sep_cast hm2 (by ac_rfl)
              let R_hdr_tail : Mem 64 → Prop :=
                (bytes (s.sub_work + 2304#64) (h.toBytes.take 928) ⋆
                  bytes ((s.sub_work + 2304#64) + 936#64) (h.toBytes.drop 936)) ⋆ R_hdr
              have h_hdr_slice :
                  bytes (s.sub_work + 2304#64) h.toBytes =
                    (bytes ((s.sub_work + 2304#64) + 928#64) (Int.toBytes 8 h.scratch_cap.toInt) ⋆
                      (bytes (s.sub_work + 2304#64) (h.toBytes.take 928) ⋆
                        bytes ((s.sub_work + 2304#64) + 936#64) (h.toBytes.drop 936))) := by
                have hs := FC.bytes_slice (s.sub_work + 2304#64) h.toBytes 928 8
                  (by rw [h.toBytes_length]; omega) (by rw [h.toBytes_length]; omega)
                rw [h.slice_scratch_cap] at hs
                exact hs
              have hm2_scr : (bytes ((s.sub_work + 2304#64) + 928#64)
                  (Int.toBytes 8 h.scratch_cap.toInt) ⋆ R_hdr_tail) m2 := by
                dsimp only [R_hdr_tail]
                have hm2_b : (bytes (s.sub_work + 2304#64) h.toBytes ⋆ R_hdr) m2 := hm2_hdr
                rw [h_hdr_slice, sep_assoc] at hm2_b
                exact hm2_b
              clear hm2 hm2_hdr
              set_option maxRecDepth 4096 in
              sym =>
                fsteps
                tactic =>
                    have hm2_hdr : (Eq (h.At (s.sub_work + 2304#64)) ⋆ R_hdr) m2 := by
                      dsimp only [R_hdr_tail] at hm2_scr
                      change (bytes (s.sub_work + 2304#64) h.toBytes ⋆ R_hdr) m2
                      rw [h_hdr_slice, sep_assoc]
                      exact hm2_scr
                    clear hm2_scr R_hdr_tail
                    dsimp only [vals, Arg.val]
                    c0_call hMaxVars
                    dsimp only [kittenMaxVarsSpec, vals, Arg.val]
                    have hmv_eq : (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat) == 0#64) =
                        (kittenMaxVars h.scratch_cap.toNat == 0) := by
                      have hbd : kittenMaxVars h.scratch_cap.toNat ≤ 8192 := by
                        unfold kittenMaxVars kittenMinScr kittenMaxVCap
                        split
                        · omega
                        · split
                          · omega
                          · simp [Nat.max_le, Nat.min_le_left]
                      apply Bool.eq_iff_iff.mpr
                      rw [beq_iff_eq, beq_iff_eq]
                      constructor <;> intro hmv
                      · have := congrArg BitVec.toNat hmv
                        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
                        exact this
                      · simp [hmv]
                    sym =>
                      fstep
                      · tactic =>
                          have hm2_raw : (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆
                              bytesMem s.dimacs_buf dimBs1 ⋆
                              cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆
                              R) m2 := by
                            have hm2_bytes : (bytes s.dimacs_buf kInitCnf10 ⋆
                                (array64 s.sub_work hdrExt ⋆ Eq (h.At (s.sub_work + 2304#64)) ⋆
                                  region ((s.sub_work + 2304#64) + 1152#64)
                                    ((s.work_end - s.sub_work).toNat - 3456) ⋆ R_ws)) m2 := by
                              dsimp only [R_hdr] at hm2_hdr
                              exact sep_cast hm2_hdr (by ac_rfl)
                            have hm2_a := bytes_to_bytesMem_frame
                              (by decide : kInitCnf10.length ≤ 2 ^ 64) hm2_bytes
                            have hm2_sw : (array64 s.sub_work hdrExt ⋆
                                Eq (h.At (s.sub_work + 2304#64)) ⋆
                                region ((s.sub_work + 2304#64) + 1152#64)
                                  ((s.work_end.toNat - s.sub_work.toNat) - 3456) ⋆
                                (bytesMem s.dimacs_buf kInitCnf10 ⋆
                                  bytesMem (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆
                                  Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ R)) m2 := by
                              rw [hsub_toNat] at hm2_a
                              dsimp only [R_ws] at hm2_a
                              exact sep_cast hm2_a (by ac_rfl)
                            have hm2_raw1 := initWorkspace_to_cecSubWorkRaw
                              (by have : cecKittenMinAvailNat = 524288 := rfl; omega)
                              hsub_fit rfl hext hm2_sw
                            have hj := bytesMem_join (a := s.dimacs_buf)
                              (p := s.dimacs_buf + 10#64)
                              (xs := kInitCnf10) (ys := dimBs.drop 10) rfl
                            have hm2_d : ((bytesMem s.dimacs_buf kInitCnf10 ⋆
                                bytesMem (s.dimacs_buf + 10#64) (dimBs.drop 10)) ⋆
                                (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆
                                  cecSubWorkRaw s.sub_work (s.work_end.toNat - s.sub_work.toNat) ⋆
                                  R)) m2 := sep_cast hm2_raw1 (by ac_rfl)
                            rw [hj] at hm2_d
                            exact sep_cast hm2_d (by ac_rfl)
                          clear hm2_hdr
                          sym =>
                            fsteps
                            tactic =>
                              rename_i m_ret hm_ret
                              let s' : CecCtxState :=
                                { s with kitten_ok := 0#32, kitten_max_v := 0#32 }
                              have hs'_eq : s' =
                                  { s with kissat_hdr := s'.kissat_hdr, kitten_ok := s'.kitten_ok,
                                           kitten_max_v := s'.kitten_max_v } := rfl
                              have hm3_ret : (cecCtxMem cxPtr s' ⋆
                                  bytesMem s.dimacs_buf dimBs1 ⋆
                                  cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
                                    (s'.kitten_ok != 0#32) s'.kissat_hdr s'.kitten_max_v.toNat ⋆
                                  R) m_ret := by
                                unfold cecSubWorkMem
                                rw [show (s'.kitten_ok != 0#32) = false from rfl]
                                simp only [Bool.false_eq_true, ↓reduceIte, cecCtxMem_eq_At]
                                simpa only [s', toCecCtx_set_kitten_ok, toCecCtx_set_kitten_max_v,
                                  ← sep_assoc] using hm_ret
                              exact hQ false s' dimBs1 m_ret hs'_eq hdimBs1_len hm3_ret
                                (fun h => False.elim (Bool.noConfusion h)) (fun _ => ⟨rfl, rfl⟩)
                      · tactic =>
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
                          have hm2_kit : (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆
                              bytesMem s.dimacs_buf dimBs1 ⋆
                              cecKittenMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
                                (s.sub_work + 2304#64)
                                (kittenMaxVars h.scratch_cap.toNat) ⋆ R) m2 := by
                            have hm2_bytes : (bytes s.dimacs_buf kInitCnf10 ⋆
                                (array64 s.sub_work hdrExt ⋆ Eq (h.At (s.sub_work + 2304#64)) ⋆
                                  region ((s.sub_work + 2304#64) + 1152#64)
                                    ((s.work_end - s.sub_work).toNat - 3456) ⋆ R_ws)) m2 := by
                              dsimp only [R_hdr] at hm2_hdr
                              exact sep_cast hm2_hdr (by ac_rfl)
                            have hm2_a := bytes_to_bytesMem_frame
                              (by decide : kInitCnf10.length ≤ 2 ^ 64) hm2_bytes
                            have hm2_sw : ((array64 s.sub_work hdrExt ⋆
                                Eq (h.At (s.sub_work + 2304#64)) ⋆
                                region ((s.sub_work + 2304#64) + 1152#64)
                                  ((s.work_end.toNat - s.sub_work.toNat) - 3456)) ⋆
                                (bytesMem s.dimacs_buf kInitCnf10 ⋆
                                  bytesMem (s.dimacs_buf + 10#64) (dimBs.drop 10) ⋆
                                  Eq ((toCecCtx s).toBytes.At cxPtr) ⋆ R)) m2 := by
                              rw [hsub_toNat] at hm2_a
                              dsimp only [R_ws] at hm2_a
                              exact sep_cast hm2_a (by ac_rfl)
                            have hm2_k := sep_mono (fun _ hx => cecKittenMem_rebuild hmin_le rfl
                              hsub_bound hext hceck hx) hm2_sw
                            have hj := bytesMem_join (a := s.dimacs_buf)
                              (p := s.dimacs_buf + 10#64)
                              (xs := kInitCnf10) (ys := dimBs.drop 10) rfl
                            have hm2_d : ((bytesMem s.dimacs_buf kInitCnf10 ⋆
                                bytesMem (s.dimacs_buf + 10#64) (dimBs.drop 10)) ⋆
                                (Eq ((toCecCtx s).toBytes.At cxPtr) ⋆
                                  cecKittenMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
                                    (s.sub_work + 2304#64)
                                    (kittenMaxVars h.scratch_cap.toNat) ⋆ R)) m2 :=
                              sep_cast hm2_k (by ac_rfl)
                            rw [hj] at hm2_d
                            exact sep_cast hm2_d (by ac_rfl)
                          clear hm2_hdr
                          sym =>
                            fsteps
                            tactic =>
                              rename_i m_ret hm_ret
                              let mv32 : BitVec 32 :=
                                BitVec.ofNat 32 (kittenMaxVars h.scratch_cap.toNat)
                              have hmv32_toNat :
                                  mv32.toNat = kittenMaxVars h.scratch_cap.toNat := by
                                change (BitVec.ofNat 32
                                  (kittenMaxVars h.scratch_cap.toNat)).toNat = _
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                              let s' : CecCtxState :=
                                { s with kissat_hdr := s.sub_work + 2304#64,
                                         kitten_max_v := mv32,
                                         kitten_ok := 1#32 }
                              have hs'_eq : s' =
                                  { s with kissat_hdr := s'.kissat_hdr,
                                           kitten_ok := s'.kitten_ok,
                                           kitten_max_v := s'.kitten_max_v } := rfl
                              have hm3_ret : (cecCtxMem cxPtr s' ⋆
                                  bytesMem s.dimacs_buf dimBs1 ⋆
                                  cecSubWorkMem s.sub_work (s.work_end.toNat - s.sub_work.toNat)
                                    (s'.kitten_ok != 0#32) s'.kissat_hdr s'.kitten_max_v.toNat ⋆
                                  R) m_ret := by
                                unfold cecSubWorkMem
                                rw [show (s'.kitten_ok != 0#32) = true from rfl]
                                simp only [↓reduceIte, cecCtxMem_eq_At]
                                rw [show s'.kitten_max_v.toNat =
                                    kittenMaxVars h.scratch_cap.toNat from hmv32_toNat]
                                dsimp only [_hp] at hm_ret
                                have hsw : BitVec.setWidth 32
                                    (BitVec.ofNat 64 (kittenMaxVars h.scratch_cap.toNat)) =
                                    mv32 := BitVec.eq_of_toNat_eq (by
                                  simp [mv32])
                                rw [hsw] at hm_ret
                                simpa only [s', toCecCtx_set_kissat_hdr,
                                  toCecCtx_set_kitten_max_v, toCecCtx_set_kitten_ok,
                                  ← sep_assoc] using hm_ret
                              exact hQ true s' dimBs1 m_ret hs'_eq hdimBs1_len hm3_ret
                                (fun _ => ⟨rfl, by rw [hmv32_toNat]; exact hmv_pos⟩)
                                (fun h => False.elim (Bool.noConfusion h))

end LeanQbe.T.Examples.Cec.Proofs.ConeSat