/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# WP Soundness Proof for `bssl_tls13_client_step`
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- Unified WP proof for `bssl_tls13_client_step(hs, in, in_len, out, out_len)` covering ALL
handshake states (`dead`/`255`, `14` `DONE`, `0`/`2` `ServerHello`/`HRR`, `3` `EE`, `4`/`5`
`CR`/`Cert`, `6` `CertVerify`, `7` `ServerFinished`, invalid states, header framing, and
fail-emit on `rc < 0`). -/
public theorem bssl_tls13_client_step_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hU24 : Γ.Has "hs_read_u24" (hsReadU24Spec ro))
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit" (bsslTls13FailEmitSpec ro))
    (hSh : Γ.Has "hs_step_server_hello_inner" (hsStepServerHelloInnerSpec ro))
    (hEe : Γ.Has "hs_step_encrypted_ext_inner" (hsStepEncryptedExtInnerSpec ro))
    (hCert : Γ.Has "hs_step_cert_inner" (hsStepCertInnerSpec ro))
    (hCv : Γ.Has "hs_step_cert_verify_inner" (hsStepCertVerifyInnerSpec ro))
    (hSf : Γ.Has "hs_step_server_finished_inner" (hsStepServerFinishedInnerSpec ro)) :
    ∀ xs m Q X, bsslTls13ClientStepSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_client_step_body xs m Q X := by
  rintro ⟨hsPtr, inPtr, inLen, outPtr, outLenPtr, ⟨⟩⟩ m Q X ⟨hs, R0, hm, hrest⟩
  unfold Func.wpRoInd bssl_tls13_client_step_body
  dsimp only
  obtain ⟨bs0, hbs0L, hm0⟩ := region_to_eq_At
    (by fperm hm : (region outLenPtr 8 ⋆ (Eq (hs.At hsPtr) ⋆ R0)) m)
  have hcell0 : (cell (t := i64) outLenPtr (BitVec.ofInt 64 (Int.ofBytes bs0)) ⋆
      (Eq (hs.At hsPtr) ⋆ R0)) m :=
    sep_mono (fun _ h => by
      rw [cell_i64_eq]; unfold cell64; rw [toBytes_ofInt_ofBytes 64 8 rfl hbs0L]; exact h) hm0
  obtain ⟨hst0, hm1_raw⟩ := store_cell (t := i64) 0#64 (by decide) hcell0
  have hm1 : (Eq (hs.At hsPtr) ⋆ (cell64 outLenPtr 0#64 ⋆ R0)) (storeMem m i64 outLenPtr 0#64) := by
    rw [cell_i64_eq] at hm1_raw; fperm hm1_raw
  clear hm1_raw hcell0 hm0 bs0 hbs0L
  refine ⟨hst0, ?_⟩
  change wpRoInd ro Γ Ψ Q X _ (storeMem m i64 outLenPtr 0#64)
  generalize storeMem m i64 outLenPtr 0#64 = m1 at hm1 ⊢
  have h1 := hrest m1 (by fperm hm1)
  by_cases hdead : hs.dead ≠ 0#8 ∨ hs.state = 255#32
  · rw [ite_eq_left hdead] at h1
    sym =>
      fsteps
      all_goals tactic =>
        first
        | fperm
        | (exfalso; rcases hdead with hd | hs255
           · have : BitVec.setWidth 32 hs.dead ≠ 0#32 := (bv8_zext32_ne_zero hs.dead).mpr hd
             bv_omega
           · bv_omega)
  · rw [ite_eq_right hdead] at h1
    have hdead0 : hs.dead = 0#8 := Classical.byContradiction fun h => hdead (Or.inl h)
    have hstNe255 : hs.state ≠ 255#32 := fun h => hdead (Or.inr h)
    by_cases hdone : hs.state = 14#32
    · rw [ite_eq_left hdone] at h1
      sym =>
        fsteps
        all_goals tactic =>
          first
          | fperm
          | (exfalso; rw [hdone, hdead0] at *; bv_omega)
    · rw [ite_eq_right hdone] at h1
      let allowPlain : BitVec 8 := if hs.state = 0#32 ∨ hs.state = 2#32 then 1#8 else 0#8
      have hfail50 :
          bsslTls13FailEmitSpec ro (hsPtr, 50#32, outPtr, outLenPtr, allowPlain, ()) m1 Q X →
          wpRoInd ro Γ Ψ Q X
            (.call (as := [i64, i32, i64, i64, i8]) (bs := [i32]) "bssl_tls13_fail_emit"
              (Arg.var hsPtr, Arg.imm 50#32, Arg.var outPtr, Arg.var outLenPtr,
                Arg.var allowPlain, ())
              fun r => .ret (Arg.var r.1, ())) m1 := fun hf =>
        wpRoInd_call_m hFailEmit hf
      refine wpRoInd_group1 (ts := []) (fun _ _ => False) ?_ (fun _ _ _ h => h.elim)
      intro Jdead _
      sym =>
        fstep; fstep; fstep; fstep; fstep
        all_goals (try (tactic => exfalso; rw [hdead0] at *; bv_omega))
        fstep; fstep; fstep
        all_goals (try (tactic => exfalso; exact hstNe255 ‹_›))
        fstep; fstep; fstep
        all_goals (try (tactic => exfalso; exact hdone ‹_›))
        ftactic =>
                -- Join point after computing `allow_plain` (i32 -> trunc 32 8)
                refine wpRoInd_group1 (ts := [i32])
                  (fun ap m' => BitVec.setWidth 8 ap.1 = allowPlain ∧ m1 = m') ?_ ?_
                · intro J hJ
                  sym =>
                    fsteps_nogrp
                    all_goals tactic =>
                      first
                      | exact ⟨by
                          have h0 : hs.state = 0#32 := ‹hs.state = 0›
                          simp [allowPlain, h0], rfl⟩
                      | exact ⟨by
                          have h2 : hs.state = 2#32 := ‹hs.state = 2›
                          simp [allowPlain, h2], rfl⟩
                      | exact ⟨by
                          have h0 : hs.state ≠ 0#32 := ‹¬ hs.state = 0›
                          have h2 : hs.state ≠ 2#32 := ‹¬ hs.state = 2›
                          simp [allowPlain, h0, h2], rfl⟩
                · rintro _ ⟨ap32, ⟨⟩⟩ _ ⟨hap, rfl⟩
                  change wpRoInd (rs := [i32]) ro Γ Ψ Q X (.let_ _ _) m1
                  rw [wpRoInd.eq_def]
                  dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1, i32]
                  rw [show BitVec.setWidth 8 ap32 = allowPlain from hap]
                  by_cases hlt4 : inLen.toNat < 4
                  · rw [ite_eq_left hlt4] at h1
                    have hult4 : BitVec.ult inLen 4#64 = true := by simp [BitVec.ult, hlt4]
                    sym =>
                      fsteps_nogrp
                      all_goals (try (tactic => exfalso; bv_omega))
                      ftactic => exact hfail50 h1
                  · rw [ite_eq_right hlt4] at h1
                    rcases h1 with ⟨msg, hml, hbr, hrest2⟩
                    have hmsgMax : msg.length < 2 ^ 64 := hml ▸ inLen.isLt
                    have hU24C : ∀ (xs : Tup Val [i64]) P E,
                        (xs.1 = inPtr + 1#64 ∧ P (hsReadU24At msg 1, ()) m1) →
                        Γ "hs_read_u24" [i64] [i32] xs m1 P E := by
                      rintro ⟨a, ⟨⟩⟩ P E ⟨rfl, hP⟩
                      exact hU24 _ _ _ _
                        (bytesReadable_hsReadU24 (off := 1) (by omega) hmsgMax hbr hP)
                    have hu24Nat : (hsReadU24At msg 1).toNat = hsReadU24Nat msg 1 :=
                      hsReadU24At_toNat msg 1
                    have hu24Z : (BitVec.setWidth 64 (hsReadU24At msg 1)).toNat =
                        hsReadU24Nat msg 1 := by
                      rw [bv32_zext64_toNat, hu24Nat]
                    have hu24Lt : hsReadU24Nat msg 1 < 2 ^ 32 := hu24Nat ▸ (hsReadU24At msg 1).isLt
                    have h4u24To : (4#64 + BitVec.setWidth 64 (hsReadU24At msg 1)).toNat =
                        4 + hsReadU24Nat msg 1 := by
                      rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, hu24Z,
                        Nat.mod_eq_of_lt (by omega)]
                    sym =>
                      fsteps_nogrp
                      all_goals (try (tactic => exfalso; bv_omega))
                      ftactic =>
                        refine wpRoInd_call_m hU24 ?_
                        dsimp only [vals, Arg.val]
                        rw [show BitVec.signExtend 64 (1 : BitVec 32) = BitVec.ofNat 64 1 by decide]
                        refine bytesReadable_hsReadU24 (off := 1) (by omega) hmsgMax hbr ?_
                        by_cases hlenBad : 4 + hsReadU24Nat msg 1 ≠ inLen.toNat
                        · rw [ite_eq_left hlenBad] at hrest2
                          have hbvNe : 4#64 + BitVec.setWidth 64 (hsReadU24At msg 1) ≠ inLen := by
                            intro h; have := congrArg BitVec.toNat h
                            rw [h4u24To] at this; exact hlenBad this
                          sym =>
                            fsteps_nogrp
                            all_goals (try (tactic => exfalso; exact hbvNe ‹_›))
                            ftactic => exact hfail50 hrest2
                        · rw [ite_eq_right hlenBad] at hrest2
                          have hbvEq : 4#64 + BitVec.setWidth 64 (hsReadU24At msg 1) = inLen :=
                            BitVec.eq_of_toNat_eq (by rw [h4u24To]; omega)
                          have hld0 : loadVal (roLoadMem ro.mem m1) i8 inPtr =
                              some (msg.getD 0 0).toBitVec := by
                            simpa using load_byte_bytesReadable (off := 0) (by omega) hmsgMax hbr
                          let mtype := msg.getD 0 0
                          let onInner : Post [i32] := fun (rc, ()) m2 =>
                            if rc.toInt < 0 then
                              bsslTls13FailEmitSpec ro
                                (hsPtr, -rc, outPtr, outLenPtr, allowPlain, ()) m2 Q X
                            else Q (rc, ()) m2
                          sym =>
                            fsteps_nogrp
                            all_goals (try (tactic => exfalso; exact ‹_ ≠ inLen› hbvEq))
                            ftactic =>
                              rw [wpRoInd.eq_def]; dsimp only [Arg.val]
                              rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 by decide,
                                BitVec.add_zero]
                              refine ⟨_, hld0, ?_⟩
                              rw [wpRoInd.eq_def]
                              dsimp only [Op.wp, op1, OpCode.wp, vals, Arg.val, lift1]
                              refine wpRoInd_group1 (ts := [i32]) (fun r m2 => onInner r m2) ?_ ?_
                              · intro Jrc hJrc
                                clear hrest hm hU24C hfail50
                                by_cases h02 : hs.state = 0#32 ∨ hs.state = 2#32
                                · rw [ite_eq_left h02] at hrest2
                                  by_cases hm2 : mtype ≠ tls3MtServerHello
                                  · rw [ite_eq_left hm2] at hrest2
                                    have hmtNe2 : (msg.getD 0 0).toBitVec ≠ 2#8 := fun h =>
                                      hm2 (UInt8.eq_of_toBitVec_eq h)
                                    sym =>
                                      fsteps_nogrp
                                      all_goals (try (tactic => exfalso; first
                                        | (apply h02.elim <;> bv_omega)
                                        | (apply hmtNe2; bv_omega)))
                                      all_goals ftactic =>
                                        exact wpRoInd_call_m hFailEmit hrest2
                                  · rw [ite_eq_right hm2] at hrest2
                                    have hmtEq2 : (msg.getD 0 0).toBitVec = 2#8 := by
                                      change mtype.toBitVec = 2#8
                                      rw [Classical.byContradiction hm2]; rfl
                                    sym =>
                                      fsteps_nogrp
                                      all_goals (try (tactic => exfalso; first
                                        | (apply h02.elim <;> bv_omega)
                                        | (apply (show (msg.getD 0 0).toBitVec ≠ 2#8 → False from
                                            fun hn => hn hmtEq2); bv_omega)))
                                      all_goals ftactic =>
                                        exact ⟨_, _, hSh _ _ _ _ hrest2, fun r m2 hr => by
                                            sym => fsteps; tactic => exact hr,
                                          fun _ _ _ _ hx => hx⟩
                                · rw [ite_eq_right h02] at hrest2
                                  have hap0 : allowPlain = 0#8 := by simp [allowPlain, h02]
                                  have hne0 : hs.state ≠ 0#32 := fun h => h02 (Or.inl h)
                                  have hne2 : hs.state ≠ 2#32 := fun h => h02 (Or.inr h)
                                  -- Step past `state == 0 || state == 2` ONCE
                                  sym =>
                                    fstep; fstep; fstep
                                    all_goals (try (tactic => exfalso; apply hne0; bv_omega))
                                    fstep; fstep; fstep
                                    all_goals (try (tactic => exfalso; apply hne2; bv_omega))
                                    ftactic =>
                                      by_cases h3 : hs.state = 3#32
                                      · rw [ite_eq_left h3] at hrest2
                                        by_cases hm8 : mtype ≠ tls3MtEncryptedExtensions
                                        · rw [ite_eq_left hm8] at hrest2
                                          have hmtNe8 : (msg.getD 0 0).toBitVec ≠ 8#8 := fun h =>
                                            hm8 (UInt8.eq_of_toBitVec_eq h)
                                          sym =>
                                            fsteps_nogrp
                                            all_goals (try (tactic => exfalso; first
                                              | (apply (show hs.state ≠ 3#32 → False from
                                                  fun hn => hn h3); bv_omega)
                                              | (apply hmtNe8; bv_omega)))
                                            ftactic =>
                                              exact wpRoInd_call_m hFailEmit hrest2
                                        · rw [ite_eq_right hm8] at hrest2
                                          have hmtEq8 : (msg.getD 0 0).toBitVec = 8#8 := by
                                            change mtype.toBitVec = 8#8
                                            rw [Classical.byContradiction hm8]; rfl
                                          sym =>
                                            fsteps_nogrp
                                            all_goals (try (tactic => exfalso; first
                                              | (apply (show hs.state ≠ 3#32 → False from
                                                  fun hn => hn h3); bv_omega)
                                              | (apply (show (msg.getD 0 0).toBitVec ≠ 8#8 → False
                                                  from
                                                  fun hn => hn hmtEq8); bv_omega)))
                                            ftactic =>
                                              exact ⟨_, _, hEe _ _ _ _ hrest2, fun r m2 hr => by
                                                  sym => fsteps; tactic => exact hr,
                                                fun _ _ _ _ hx => hx⟩
                                      · rw [ite_eq_right h3] at hrest2
                                        -- Step past `state == 3` ONCE
                                        sym =>
                                          fstep; fstep; fstep
                                          all_goals (try (tactic => exfalso; apply h3; bv_omega))
                                          ftactic =>
                                            by_cases h45 : hs.state = 4#32 ∨ hs.state = 5#32
                                            · rw [ite_eq_left h45] at hrest2
                                              sym =>
                                                fsteps_nogrp
                                                all_goals (try (tactic =>
                                                  exfalso; apply h45.elim <;> bv_omega))
                                                all_goals ftactic =>
                                                  exact ⟨_, _, hCert _ _ _ _ hrest2,
                                                    fun r m2 hr => by
                                                      sym => fsteps; tactic => exact hr,
                                                    fun _ _ _ _ hx => hx⟩
                                            · rw [ite_eq_right h45] at hrest2
                                              have hne4 : hs.state ≠ 4#32 := fun h => h45 (Or.inl h)
                                              have hne5 : hs.state ≠ 5#32 := fun h => h45 (Or.inr h)
                                              -- Step past `state == 4 || state == 5` ONCE
                                              sym =>
                                                fstep; fstep; fstep
                                                all_goals (try (tactic =>
                                                  exfalso; apply hne4; bv_omega))
                                                fstep; fstep; fstep
                                                all_goals (try (tactic =>
                                                  exfalso; apply hne5; bv_omega))
                                                ftactic =>
                                                  by_cases h6 : hs.state = 6#32
                                                  · rw [ite_eq_left h6] at hrest2
                                                    by_cases hm15 : mtype ≠ tls3MtCertificateVerify
                                                    · rw [ite_eq_left hm15] at hrest2
                                                      have hmtNe15 :
                                                          (msg.getD 0 0).toBitVec ≠ 15#8 := fun h =>
                                                        hm15 (UInt8.eq_of_toBitVec_eq h)
                                                      sym =>
                                                        fsteps_nogrp
                                                        all_goals (try (tactic => exfalso; first
                                                          | (apply (show hs.state ≠ 6#32 → False
                                                              from fun hn => hn h6); bv_omega)
                                                          | (apply hmtNe15; bv_omega)))
                                                        ftactic =>
                                                          exact wpRoInd_call_m hFailEmit hrest2
                                                    · rw [ite_eq_right hm15] at hrest2
                                                      have hmtEq15 :
                                                          (msg.getD 0 0).toBitVec = 15#8 := by
                                                        change mtype.toBitVec = 15#8
                                                        rw [Classical.byContradiction hm15]; rfl
                                                      sym =>
                                                        fsteps_nogrp
                                                        all_goals (try (tactic => exfalso; first
                                                          | (apply (show hs.state ≠ 6#32 → False
                                                              from fun hn => hn h6); bv_omega)
                                                          | (apply (show (msg.getD 0 0).toBitVec ≠
                                                              15#8 → False from
                                                              fun hn => hn hmtEq15); bv_omega)))
                                                        ftactic =>
                                                          exact ⟨_, _, hCv _ _ _ _ hrest2,
                                                            fun r m2 hr => by
                                                              sym => fsteps; tactic => exact hr,
                                                            fun _ _ _ _ hx => hx⟩
                                                  · rw [ite_eq_right h6] at hrest2
                                                    -- Step past `state == 6` ONCE
                                                    sym =>
                                                      fstep; fstep; fstep
                                                      all_goals (try (tactic =>
                                                        exfalso; apply h6; bv_omega))
                                                      ftactic =>
                                                        by_cases h7 : hs.state = 7#32
                                                        · rw [ite_eq_left h7] at hrest2
                                                          by_cases hm20 : mtype ≠ tls3MtFinished
                                                          · rw [ite_eq_left hm20] at hrest2
                                                            have hmtNe20 :
                                                                (msg.getD 0 0).toBitVec ≠ 20#8 :=
                                                              fun h =>
                                                              hm20 (UInt8.eq_of_toBitVec_eq h)
                                                            sym =>
                                                              fsteps_nogrp
                                                              all_goals (try (tactic =>
                                                                exfalso; first
                                                                | (apply (show hs.state ≠ 7#32 →
                                                                    False from fun hn => hn h7)
                                                                   bv_omega)
                                                                | (apply hmtNe20; bv_omega)))
                                                              ftactic =>
                                                                exact wpRoInd_call_m
                                                                  hFailEmit hrest2
                                                          · rw [ite_eq_right hm20] at hrest2
                                                            have hmtEq20 :
                                                                (msg.getD 0 0).toBitVec = 20#8 := by
                                                              change mtype.toBitVec = 20#8
                                                              rw [Classical.byContradiction hm20]
                                                              rfl
                                                            sym =>
                                                              fsteps_nogrp
                                                              all_goals (try (tactic =>
                                                                exfalso; first
                                                                | (apply (show hs.state ≠ 7#32 →
                                                                    False from fun hn => hn h7)
                                                                   bv_omega)
                                                                | (apply (show
                                                                    (msg.getD 0 0).toBitVec ≠ 20#8
                                                                    → False from
                                                                    fun hn => hn hmtEq20)
                                                                   bv_omega)))
                                                              ftactic =>
                                                                exact ⟨_, _, hSf _ _ _ _ hrest2,
                                                                  fun r m2 hr => (by
                                                                    sym =>
                                                                      fsteps
                                                                      tactic => exact hr),
                                                                  fun _ _ _ _ hx => hx⟩
                                                        · rw [ite_eq_right h7] at hrest2
                                                          sym =>
                                                            fsteps
                                                            all_goals (try (tactic =>
                                                              exfalso; apply h7; bv_omega))
                                                            tactic =>
                                                              change onInner (-80#32, ()) m1
                                                              dsimp only [onInner]
                                                              rw [ite_eq_left
                                                                  (by decide :
                                                                    (-80#32 : BitVec 32).toInt < 0),
                                                                show -(-80#32 : BitVec 32) = 80#32
                                                                  by decide, hap0]
                                                              exact hrest2
                              · rintro _ ⟨rc, ⟨⟩⟩ m2 hon
                                by_cases hneg : rc.toInt < 0
                                · dsimp only [onInner] at hon; rw [ite_eq_left hneg] at hon
                                  have hsltT : BitVec.slt rc 0 = true := by
                                    simp [BitVec.slt, hneg]
                                  sym =>
                                    fsteps_nogrp
                                    all_goals (try (tactic => exfalso; first
                                      | (have : ¬ rc.toInt < 0 := by
                                           have := ‹¬ BitVec.slt rc 0 = true›
                                           simp [BitVec.slt] at this; exact this
                                         exact this hneg)
                                      | bv_omega))
                                    ftactic => exact wpRoInd_call_m hFailEmit hon
                                · dsimp only [onInner] at hon; rw [ite_eq_right hneg] at hon
                                  have hsltF : BitVec.slt rc 0 = false := by
                                    simp [BitVec.slt, hneg]
                                  sym =>
                                    fsteps_nogrp
                                    all_goals tactic =>
                                      first
                                      | exact hon
                                      | (exfalso; first
                                         | (have : rc.toInt < 0 := by
                                              have := ‹BitVec.slt rc 0 = true›
                                              simp [BitVec.slt] at this; exact this
                                            exact hneg this)
                                         | bv_omega)

#assert_std3 bssl_tls13_client_step_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
