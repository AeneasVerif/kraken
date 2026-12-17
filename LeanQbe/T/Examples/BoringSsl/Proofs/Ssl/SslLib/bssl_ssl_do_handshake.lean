/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib.bssl_ssl_do_handshake
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib.Basic
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_ssl_do_handshake` (Client & Server TLS 1.3 BIO Handshake)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HeaderM7b
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx
open scoped LeanQbe.T.FC

private theorem bv8_zext32_eq_1_dh (b : BitVec 8) :
    (BitVec.setWidth 32 b = 1#32) ↔ (b = 1#8) := by revert b; decide

private theorem unwind_slot_dh {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p n ⋆ R) m) : ∃ mRest, (Eq mRest ⋆ region p n) m ∧ R mRest := by
  have hc : (R ⋆ region p n) m := by fperm h
  obtain ⟨mRest, mSlot, hu, hd, hR, hS⟩ := sep_iff.mp hc
  exact ⟨mRest, sep_iff.mpr ⟨mRest, mSlot, hu, hd, rfl, hS⟩, hR⟩

private theorem unwind_two_dh {p1 p2 : BitVec 64} {n1 n2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p1 n1 ⋆ region p2 n2 ⋆ R) m) :
    ∃ m1, (Eq m1 ⋆ region p1 n1) m ∧ ∃ m2, (Eq m2 ⋆ region p2 n2) m1 ∧ R m2 := by
  have h1 : (region p1 n1 ⋆ (region p2 n2 ⋆ R)) m := by fperm h
  obtain ⟨m1, hu1, hm1⟩ := unwind_slot_dh h1
  obtain ⟨m2, hu2, hR⟩ := unwind_slot_dh hm1
  exact ⟨m1, hu1, m2, hu2, hR⟩

private theorem cell64_to_reg8_dh {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v ⋆ R) m) : (region p 8 ⋆ R) m :=
  sep_mono (fun _ hx => ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 _, hx.symm⟩) h

private theorem bytes_to_reg_dh {p : BitVec 64} {n : Nat} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = n) (h : (bytes p bs ⋆ R) m) :
    (region p n ⋆ R) m :=
  sep_mono (fun _ hx => ⟨bs, hl, hx.symm⟩) h

/-- Dead or error-state fast-fail path of `bssl_ssl_do_handshake`. -/
private theorem do_handshake_dead_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (sslPtr : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hs0 : sslPtr ≠ 0#64) (ssl : BSSL_SSL) (R : Mem 64 → Prop)
    (hm : (Eq (ssl.At sslPtr) ⋆ R) m) (hm0 : ssl.mode_set ≠ 0#8)
    (hdead : ssl.srv.hs.dead ≠ 0#8 ∨ ssl.err_code ≠ 0#32)
    (hQ : ∀ m0,
      let ec := if ssl.err_code = 0#32 then 80#32 else ssl.err_code
      (Eq (({ ssl with rwstate := 0#32, err_code := ec }).At sslPtr) ⋆ R) m0 →
      Q (-1#32, ()) m0) :
    Func.wpRoInd ro Γ Ψ bssl_ssl_do_handshake_body (sslPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_ssl_do_handshake_body]
  have hm0' : BitVec.setWidth 32 ssl.mode_set ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hm0
  by_cases hec0 : ssl.err_code = 0#32
  · rw [ite_eq_left hec0] at hQ
    have hd : ssl.srv.hs.dead ≠ 0#8 := hdead.resolve_right (fun h => h hec0)
    have hd' : BitVec.setWidth 32 ssl.srv.hs.dead ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hd
    sym => fsteps; ftactic => framecalc
  · rw [ite_eq_right hec0] at hQ
    by_cases hd : ssl.srv.hs.dead = 0#8
    · have hd' : BitVec.setWidth 32 ssl.srv.hs.dead = 0#32 := by rw [hd]; decide
      sym => fsteps; ftactic => framecalc
    · have hd' : BitVec.setWidth 32 ssl.srv.hs.dead ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hd
      sym => fsteps; ftactic => framecalc

-- preflight: allow-maxhb: multi-flight client/server BIO handshake state-machine WP proof
set_option maxHeartbeats 1200000 in
/-- Client-mode (`mode_set = 1`) path of `bssl_ssl_do_handshake`. -/
private theorem do_handshake_client_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {flushSpec : Spec [i64] [i32]} {randNzSpec : Spec [i64, i64, i64] [i32]}
    {failClosedSpec : Spec [i64, i32] []}
    {buildChSpec : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    {readNextSpec : Spec [i64, i8, i64] [i32]}
    {cliRecvSpec : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    {consumeSpec : Spec [i64, i64] []}
    (hFlush : Γ.Has "ssl_flush_write_buf" flushSpec) (hFlushMono : flushSpec.Mono)
    (hRandNz : Γ.Has "ssl_rand_bytes_nonzero" randNzSpec) (hRandNzMono : randNzSpec.Mono)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hFailClosed : Γ.Has "bssl_tls13_fail_closed" failClosedSpec)
    (hFailClosedMono : failClosedSpec.Mono)
    (hBuildCh : Γ.Has "bssl_tls13_build_client_hello_rec" buildChSpec)
    (hBuildChMono : buildChSpec.Mono)
    (hReadNext : Γ.Has "ssl_read_next_record" readNextSpec) (hReadNextMono : readNextSpec.Mono)
    (hCliRecv : Γ.Has "bssl_tls13_client_recv_record_cap" cliRecvSpec)
    (hCliRecvMono : cliRecvSpec.Mono)
    (hConsume : Γ.Has "sl_consume_read_buf" consumeSpec) (hConsumeMono : consumeSpec.Mono)
    (sslPtr : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hs0 : sslPtr ≠ 0#64) (ssl : BSSL_SSL) (R : Mem 64 → Prop)
    (hm : (Eq (ssl.At sslPtr) ⋆ R) m) (hmode1 : ssl.mode_set = 1#8)
    (hd0 : ssl.srv.hs.dead = 0#8) (hec0 : ssl.err_code = 0#32)
    (hrest :
      let ssl0 := { ssl with rwstate := 0#32 }
      ∀ m0, (Eq (ssl0.At sslPtr) ⋆ R) m0 →
        flushSpec (sslPtr, ()) m0
          (fun (fl, ()) m1 =>
            if fl.sle 0#32 then Q (fl, ()) m1
            else
              ∃ (ssl1 : BSSL_SSL) (R1 : Mem 64 → Prop),
                (Eq (ssl1.At sslPtr) ⋆ R1) m1 ∧ ssl1.mode_set = ssl.mode_set ∧
                doHsClientPostFlush flushSpec randNzSpec failClosedSpec buildChSpec
                  readNextSpec cliRecvSpec consumeSpec sslPtr Q ssl1 R1 m1)
          (fun _ _ _ _ => False)) :
    Func.wpRoInd ro Γ Ψ bssl_ssl_do_handshake_body (sslPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_ssl_do_handshake_body]
  have hm0' : BitVec.setWidth 32 ssl.mode_set ≠ 0#32 := by rw [hmode1]; decide
  have hd0' : BitVec.setWidth 32 ssl.srv.hs.dead = 0#32 := by rw [hd0]; decide
  sym =>
    fsteps_nogrp; ftactic =>
      rename_i m0 hm0s _
      let ssl0 := { ssl with rwstate := 0#32 }
      have hm0' : (Eq (ssl0.At sslPtr) ⋆ R) m0 := by
        dsimp only [ssl0, BSSL_SSL.At]; framecalc using hm0s
      refine wpRoInd_call_m hFlush
        (hFlushMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) (hrest m0 hm0'))
      rintro ⟨fl, ⟨⟩⟩ m1 h1; dsimp only at h1
      by_cases hfl : fl.sle 0#32 = true
      · rw [ite_eq_left hfl] at h1; sym => fsteps
      · rw [ite_eq_right hfl] at h1; rcases h1 with ⟨ssl1, R1, hm1, hmEq, hrest1⟩
        dsimp only [doHsClientPostFlush] at hrest1
        have hcli' : BitVec.setWidth 32 ssl1.mode_set = 1#32 :=
          (bv8_zext32_eq_1_dh _).mpr (hmEq.trans hmode1)
        by_cases hdoneC : ssl1.srv.hs.state = 14#32
        · rw [ite_eq_left hdoneC] at hrest1; sym => fsteps; ftactic => framecalc
        · rw [ite_eq_right hdoneC] at hrest1
          sym =>
            fstep; ftactic =>
              refine FC.Head.head_wpRoInd_jnz rfl (fun h => absurd h hfl) fun _ => ?_
              sym =>
                fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                ftactic =>
                  refine FC.Head.wpRoInd_join_group (ts := [i32])
                    (fun (_, ()) mL0 =>
                      ∃ n, doHsClientLoopInv flushSpec readNextSpec cliRecvSpec
                        consumeSpec sslPtr Q n mL0) ?_ ?_
                  · rintro _ ⟨flIn, ⟨⟩⟩ mL0 ⟨n0, hinv0⟩
                    refine aead_wpRoInd_loop1 (ts := [i32])
                      (fun k _ ml => doHsClientLoopInv flushSpec readNextSpec cliRecvSpec
                        consumeSpec sslPtr Q k ml) ?_ ?_
                    · rintro JL k ⟨curFl, ⟨⟩⟩ ml ih hinvK
                      cases k with
                      | zero =>
                        rcases hinvK with ⟨sslL, RL, hst14, hml, hQend⟩
                        sym => fsteps; ftactic => framecalc
                      | succ k' =>
                        rcases hinvK with ⟨sslL, RL, hml, hstep⟩
                        by_cases hst14 : sslL.srv.hs.state = 14#32
                        · rw [ite_eq_left hst14] at hstep; sym => fsteps; ftactic => framecalc
                        · rw [ite_eq_right hst14] at hstep
                          let ap32 : BitVec 32 :=
                            if sslL.srv.hs.state = 0#32 ∨ sslL.srv.hs.state = 2#32 then 1#32
                            else 0#32
                          have hapT : BitVec.setWidth 8 ap32 =
                              if sslL.srv.hs.state = 0#32 ∨ sslL.srv.hs.state = 2#32 then 1#8
                              else 0#8 := by dsimp only [ap32]; split <;> decide
                          sym =>
                            fstep; fstep; fstep; ftactic =>
                              refine FC.Head.wpRoInd_join_group (ts := [i32])
                                (fun (apV, ()) mAp => apV = ap32 ∧ mAp = ml) ?_ ?_
                              · rintro _ ⟨apV, ⟨⟩⟩ mAp ⟨rfl, hmApEq⟩
                                subst hmApEq
                                sym =>
                                  fstep; ftactic =>
                                    refine FC.Head.head_wpRoInd_stackalloc hml
                                      ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                                    intro rlenPtr segR _ hRL _ mS hmS doneR hdoneR
                                    have haddrR : rlenPtr + BitVec.signExtend 64 (0 : BitVec 32) *
                                        (8 : BitVec 64) = rlenPtr := by simp
                                    sym =>
                                      fsteps_nogrp; ftactic =>
                                        rename_i mS1 hmS1
                                        have hmS1' : (cell64 rlenPtr 0#64 ⋆
                                            Eq (sslL.At sslPtr) ⋆ RL) mS1 := by
                                          dsimp only [BSSL_SSL.At]; framecalc using hmS1
                                        refine wpRoInd_call_m hReadNext
                                          (hReadNextMono _ _ _ _ _ _ ?_
                                            (fun _ _ _ _ hf => False.elim hf)
                                            (by dsimp only [vals, Arg.val]; rw [haddrR, hapT]
                                                exact hstep rlenPtr mS1 hmS1'))
                                        rintro ⟨rr, ⟨⟩⟩ m2 h2; dsimp only at h2
                                        by_cases hrr : rr.sle 0#32 = true
                                        · rw [ite_eq_left hrr] at h2
                                          rcases h2 with ⟨R2, hm2, hQ2⟩
                                          obtain ⟨mR, hUnw, hR⟩ := unwind_slot_dh hm2
                                          sym => fsteps; ftactic => exact ⟨mR, hUnw, hQ2 mR hR⟩
                                        · rw [ite_eq_right hrr] at h2
                                          rcases h2 with ⟨rlen, ssl2, R2, hm2, hrest2⟩
                                          have hm2' : (cell64 (rlenPtr + BitVec.signExtend 64
                                              (0 : BitVec 32) * (8 : BitVec 64)) rlen ⋆
                                              Eq (ssl2.At sslPtr) ⋆ R2) m2 := by
                                            rw [haddrR]; exact hm2
                                          clear hm2
                                          sym =>
                                            fstep; ftactic =>
                                              refine FC.Head.head_wpRoInd_jnz rfl
                                                (fun h => absurd h hrr) fun _ => ?_
                                              refine FC.Head.head_wpRoInd_stackalloc hm2'
                                                ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                                              intro outLenPtr segO _ hOL _ mO hmO doneO hdoneO
                                              have haddrO : outLenPtr + BitVec.signExtend 64
                                                  (0 : BitVec 32) * (8 : BitVec 64) =
                                                  outLenPtr := by simp
                                              sym =>
                                                fsteps_nogrp; ftactic =>
                                                  rename_i mO1 hmO1
                                                  have hmO1' : (cell64 outLenPtr 0#64 ⋆
                                                      cell64 rlenPtr rlen ⋆ Eq (ssl2.At sslPtr) ⋆
                                                      R2) mO1 := by
                                                    rw [haddrR] at hmO1; dsimp only [BSSL_SSL.At]
                                                    framecalc using hmO1
                                                  refine wpRoInd_call_m hCliRecv
                                                    (hCliRecvMono _ _ _ _ _ _ ?_
                                                      (fun _ _ _ _ hf => False.elim hf)
                                                      (by dsimp only [vals, Arg.val]; rw [haddrO]
                                                          exact hrest2 outLenPtr mO1 hmO1'))
                                                  rintro ⟨rc, ⟨⟩⟩ m4 ⟨rlen4, R4, hm4, hCons⟩
                                                  rw [← haddrR] at hm4
                                                  sym =>
                                                    fsteps_nogrp; ftactic =>
                                                      refine wpRoInd_call_m hConsume
                                                        (hConsumeMono _ _ _ _ _ _ ?_
                                                          (fun _ _ _ _ hf => False.elim hf) hCons)
                                                      rintro ⟨⟩ m5 ⟨outLen, ssl5, R5, hm5, hrest5⟩
                                                      rw [← haddrO] at hm5
                                                      let ssl5' : BSSL_SSL :=
                                                        if outLen ≠ 0#64 then
                                                          { ssl5 with write_buf_off := 0#64,
                                                                      write_buf_len := outLen }
                                                        else ssl5
                                                      refine FC.Head.wpRoInd_join_group (ts := [])
                                                        (fun () m6 => (cell64 outLenPtr outLen ⋆
                                                          region rlenPtr 8 ⋆ Eq (ssl5'.At sslPtr) ⋆
                                                          R5) m6) ?_ ?_
                                                      · rintro _ ⟨⟩ m6 hm6
                                                        have hm6' : (cell64 (outLenPtr +
                                                            BitVec.signExtend 64 (0 : BitVec 32) *
                                                            (8 : BitVec 64)) outLen ⋆
                                                            region rlenPtr 8 ⋆ Eq (ssl5'.At sslPtr)
                                                            ⋆ R5) m6 := by rw [haddrO]; exact hm6
                                                        have h6 := hrest5 m6 hm6; clear hm6
                                                        by_cases hrcN : rc.slt 0#32 = true
                                                        · rw [ite_eq_left hrcN] at h6
                                                          sym =>
                                                            fsteps_nogrp; ftactic =>
                                                              refine wpRoInd_call_m hFlush
                                                                (hFlushMono _ _ _ _ _ _ ?_
                                                                  (fun _ _ _ _ hf => False.elim hf)
                                                                  h6)
                                                              rintro ⟨_, ⟨⟩⟩ m7 ⟨ssl7, R7, hm7, hQ7⟩
                                                              sym => fsteps; ftactic =>
                                                                rename_i m8 hm8
                                                                let sslE := { ssl7 with
                                                                  err_code := 0#32 - rc,
                                                                  read_shutdown := 2#8,
                                                                  write_shutdown := 2#8 }
                                                                obtain ⟨mA, huA, mB, huB, hR⟩ :=
                                                                  unwind_two_dh (by
                                                                    dsimp only [sslE, BSSL_SSL.At]
                                                                    framecalc using hm8 :
                                                                      (region outLenPtr 8 ⋆
                                                                        region rlenPtr 8 ⋆
                                                                        (Eq (sslE.At sslPtr) ⋆ R7))
                                                                        m8)
                                                                exact ⟨mA, huA, mB, huB, hQ7 mB hR⟩
                                                        · rw [ite_eq_right hrcN] at h6
                                                          by_cases ho0 : outLen = 0#64
                                                          · subst ho0
                                                            rw [ite_eq_right (by simp)] at h6
                                                            sym => fsteps_nogrp; ftactic =>
                                                              have hreg : (region outLenPtr 8 ⋆
                                                                  region rlenPtr 8 ⋆
                                                                  (Eq (ssl5'.At sslPtr) ⋆ R5))
                                                                  m6 := by
                                                                have h1 := cell64_to_reg8_dh (by
                                                                  rw [haddrO] at hm6'
                                                                  fperm hm6' : (cell64 outLenPtr
                                                                    0#64 ⋆ (region rlenPtr 8 ⋆
                                                                    (Eq (ssl5'.At sslPtr) ⋆ R5)))
                                                                    m6)
                                                                fperm h1
                                                              obtain ⟨mA, huA, mB, huB, hR⟩ :=
                                                                unwind_two_dh hreg
                                                              refine ⟨mA, huA, ?_⟩
                                                              sym => fsteps_nogrp; ftactic =>
                                                                refine ⟨mB, huB, ?_⟩
                                                                sym => fsteps_nogrp; ftactic =>
                                                                  exact ih k' (curFl, ()) mB
                                                                    (Nat.lt_succ_self _) (h6 mB hR)
                                                          · rw [ite_eq_left ho0] at h6
                                                            have hoPos : 0 < outLen.toNat :=
                                                              Classical.byContradiction fun h =>
                                                                ho0 (BitVec.eq_of_toNat_eq
                                                                  (by simp; omega))
                                                            sym => fsteps_nogrp; ftactic =>
                                                              refine wpRoInd_call_m hFlush
                                                                (hFlushMono _ _ _ _ _ _ ?_
                                                                  (fun _ _ _ _ hf => False.elim hf)
                                                                  h6)
                                                              rintro ⟨fl2, ⟨⟩⟩ m7 ⟨R7, hm7, hQ7⟩
                                                              obtain ⟨mA, huA, mB, huB, hR⟩ :=
                                                                unwind_two_dh hm7
                                                              have h7 := hQ7 mB hR
                                                              by_cases hfl2 : fl2.sle 0#32 = true
                                                              · rw [ite_eq_left hfl2] at h7
                                                                sym => fsteps; ftactic =>
                                                                  exact ⟨mA, huA, mB, huB, h7⟩
                                                              · rw [ite_eq_right hfl2] at h7
                                                                sym => fsteps_nogrp; ftactic =>
                                                                  refine ⟨mA, huA, ?_⟩
                                                                  sym => fsteps_nogrp; ftactic =>
                                                                    refine ⟨mB, huB, ?_⟩
                                                                    sym => fsteps_nogrp; ftactic =>
                                                                      exact ih k' (fl2, ()) mB
                                                                        (Nat.lt_succ_self _) h7
                                                      · intro Jw hJw
                                                        by_cases ho0 : outLen = 0#64
                                                        · subst ho0; sym => fsteps_nogrp; ftactic =>
                                                            rw [haddrO] at hm5
                                                            dsimp only [ssl5']
                                                            rw [ite_eq_right (by simp)]; exact hm5
                                                        · have hoPos : 0 < outLen.toNat :=
                                                            Classical.byContradiction fun h =>
                                                              ho0 (BitVec.eq_of_toNat_eq
                                                                (by simp; omega))
                                                          sym => fsteps_nogrp; ftactic =>
                                                            rename_i m6 hm6; rw [haddrO] at hm6
                                                            have hssl5 : ssl5' = { ssl5 with
                                                                write_buf_off := 0#64,
                                                                write_buf_len := outLen } := by
                                                              dsimp only [ssl5']
                                                              rw [ite_eq_left ho0]
                                                            rw [hssl5]; framecalc using hm6
                              · intro Jap hJap
                                by_cases h0 : sslL.srv.hs.state = 0#32
                                · sym => fsteps; ftactic =>
                                    exact ⟨by dsimp only [ap32]; rw [ite_eq_left (Or.inl h0)]; rfl,
                                      rfl⟩
                                · by_cases h2 : sslL.srv.hs.state = 2#32
                                  · sym => fsteps; ftactic =>
                                      exact ⟨by dsimp only [ap32]; rw [ite_eq_left (Or.inr h2)];
                                                rfl, rfl⟩
                                  · sym => fsteps; ftactic =>
                                      exact ⟨by dsimp only [ap32]
                                                rw [ite_eq_right (by rintro (h | h) <;>
                                                  contradiction)]; rfl, rfl⟩
                    · intro JL hJL
                      sym => fsteps_nogrp; ftactic => exact hJL n0 (flIn, ()) mL0 hinv0
                  · intro Jinit hJinit
                    by_cases hiq : ssl1.init_flight_queued = 0#8
                    · rw [ite_eq_left hiq] at hrest1
                      have hiq' : BitVec.setWidth 32 ssl1.init_flight_queued = 0#32 := by
                        rw [hiq]; decide
                      sym =>
                        fstep; fstep; fstep; fstep; fstep; ftactic =>
                          refine FC.Head.head_wpRoInd_stackalloc hm1
                            ⟨by decide, ⟨16, rfl⟩, by decide⟩ ?_
                          intro sidPtr segSid _ hSidL _ mSid hmSid doneS hdoneS
                          have hadd01 (p : BitVec 64) :
                              p + BitVec.signExtend 64 (0 : BitVec 32) = p := by simp
                          sym =>
                            fsteps_nogrp; ftactic =>
                              rename_i mSid1 pkSid _ _ hmSid1
                              have hmSid1' : (region sidPtr 32 ⋆ Eq (ssl1.At sslPtr) ⋆ R1)
                                  mSid1 := by
                                have h1 : (bytes sidPtr pkSid ⋆
                                    (Eq (ssl1.At sslPtr) ⋆ R1)) mSid1 := by
                                  dsimp only [BSSL_SSL.At]; fperm hmSid1
                                have h2 := bytes_to_reg_dh (by omega : pkSid.length = 32) h1
                                fperm h2
                              have hFailSid : ∀ mf,
                                  (∃ Rf, (region sidPtr 32 ⋆ Rf) mf ∧
                                    ∀ mZ, (Eq ((List.replicate 32 0).At sidPtr) ⋆ Rf) mZ →
                                      failClosedSpec (sslPtr, 80#32, ()) mZ
                                        (fun () mfc => ∃ (sslF : BSSL_SSL) (Rfc : Mem 64 → Prop),
                                          (region sidPtr 32 ⋆ Eq (sslF.At sslPtr) ⋆ Rfc) mfc ∧
                                          ∀ mEnd, (Eq (({ sslF with err_code := 80#32 }).At sslPtr)
                                            ⋆ Rfc) mEnd → Q (-1#32, ()) mEnd)
                                        (fun _ _ _ _ => False)) → J () mf := by
                                rintro mf ⟨Rf, hmf, hZ⟩; apply hJ () mf
                                sym =>
                                  fsteps_nogrp; ftactic =>
                                    refine wpRoInd_call_m hMemzero
                                      ⟨Rf, by dsimp only [vals, Arg.val]; rw [hadd01]; exact hmf,
                                        fun mZ hmZ => ?_⟩
                                    rw [hadd01] at hmZ
                                    refine wpRoInd_call_m hFailClosed
                                      (hFailClosedMono _ _ _ _ _ _ ?_
                                        (fun _ _ _ _ hf => False.elim hf) (hZ mZ hmZ))
                                    rintro ⟨⟩ mfc ⟨sslF, Rfc, hmfc, hQend⟩
                                    sym => fsteps; ftactic =>
                                      rename_i mEnd hmEnd
                                      let sslE := { sslF with err_code := 80#32 }
                                      obtain ⟨mRest, hUnw, hR⟩ := unwind_slot_dh (by
                                        dsimp only [sslE, BSSL_SSL.At]
                                        framecalc using hmEnd :
                                          (region sidPtr 32 ⋆ (Eq (sslE.At sslPtr) ⋆ Rfc)) mEnd)
                                      exact ⟨mRest, hUnw, hQend mRest hR⟩
                              refine wpRoInd_call_m hRandNz
                                (hRandNzMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf)
                                  (by dsimp only [vals, Arg.val]; rw [hadd01]
                                      exact hrest1 sidPtr mSid1 hmSid1'))
                              rintro ⟨r1, ⟨⟩⟩ m2 h2
                              by_cases hr1 : r1 = 0#32
                              · subst hr1; rw [ite_eq_left rfl] at h2
                                sym => fstep; fstep; ftactic =>
                                  exact FC.Head.head_wpRoInd_jump rfl rfl (hFailSid m2 h2)
                              · rw [ite_eq_right hr1] at h2
                                sym => fsteps_nogrp; ftactic =>
                                  refine wpRoInd_call_m hRandNz
                                    (hRandNzMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf)
                                      (by dsimp only [vals, Arg.val]; rw [hadd01]; exact h2))
                                  rintro ⟨r2, ⟨⟩⟩ m3 h3
                                  by_cases hr2 : r2 = 0#32
                                  · subst hr2; rw [ite_eq_left rfl] at h3
                                    sym => fstep; fstep; ftactic =>
                                      exact FC.Head.head_wpRoInd_jump rfl rfl (hFailSid m3 h3)
                                  · rw [ite_eq_right hr2] at h3
                                    sym => fsteps_nogrp; ftactic =>
                                      refine wpRoInd_call_m hRandNz
                                        (hRandNzMono _ _ _ _ _ _ ?_
                                          (fun _ _ _ _ hf => False.elim hf)
                                          (by dsimp only [vals, Arg.val]; rw [hadd01]; exact h3))
                                      rintro ⟨r3, ⟨⟩⟩ m4 h4
                                      by_cases hr3 : r3 = 0#32
                                      · subst hr3; rw [ite_eq_left rfl] at h4
                                        sym => fstep; fstep; ftactic =>
                                          exact FC.Head.head_wpRoInd_jump rfl rfl (hFailSid m4 h4)
                                      · rw [ite_eq_right hr3] at h4
                                        rcases h4 with ⟨ssl4, R4, hm4, hrest4⟩
                                        sym => fstep; fstep; ftactic =>
                                          refine FC.Head.head_wpRoInd_stackalloc hm4
                                            ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                                          intro chLenPtr segC _ hCL _ mC hmC doneC hdoneC
                                          have haddrC : chLenPtr + BitVec.signExtend 64
                                              (0 : BitVec 32) * (8 : BitVec 64) = chLenPtr := by
                                            simp
                                          sym => fsteps_nogrp; ftactic =>
                                            rename_i mC1 hmC1
                                            have hmC1' : (cell64 chLenPtr 0#64 ⋆
                                                Eq (ssl4.At sslPtr) ⋆ R4) mC1 := by
                                              dsimp only [BSSL_SSL.At]; framecalc using hmC1
                                            refine wpRoInd_call_m hBuildCh
                                              (hBuildChMono _ _ _ _ _ _ ?_
                                                (fun _ _ _ _ hf => False.elim hf)
                                                (by dsimp only [vals, Arg.val]; rw [hadd01, haddrC]
                                                    exact hrest4 chLenPtr mC1 hmC1'))
                                            rintro ⟨chOk, ⟨⟩⟩ m6 ⟨R6, hm6, hZ6⟩
                                            sym => fsteps_nogrp; ftactic =>
                                              refine wpRoInd_call_m hMemzero
                                                ⟨R6, by dsimp only [vals, Arg.val]; rw [hadd01]
                                                        exact hm6, fun m7 hm7 => ?_⟩
                                              rw [hadd01] at hm7; have h7 := hZ6 m7 hm7
                                              by_cases hch : chOk = 1#32
                                              · subst hch; rw [ite_eq_right (by simp)] at h7
                                                rcases h7 with ⟨chLen, ssl7, R7, hm7c, hrest7⟩
                                                have hm7c' : (cell64 (chLenPtr + BitVec.signExtend
                                                    64 (0 : BitVec 32) * (8 : BitVec 64)) chLen ⋆
                                                    Eq (ssl7.At sslPtr) ⋆ R7) m7 := by
                                                  rw [haddrC]; exact hm7c
                                                clear hm7c
                                                sym => fsteps_nogrp; ftactic =>
                                                  rename_i m8 hm8
                                                  let ssl8 := { ssl7 with
                                                    write_buf_off := 0#64, write_buf_len := chLen,
                                                    init_flight_queued := 1#8 }
                                                  have hm8' : (cell64 chLenPtr chLen ⋆
                                                      Eq (ssl8.At sslPtr) ⋆ R7) m8 := by
                                                    rw [haddrC] at hm8
                                                    dsimp only [ssl8, BSSL_SSL.At]
                                                    framecalc using hm8
                                                  refine wpRoInd_call_m hFlush
                                                    (hFlushMono _ _ _ _ _ _ ?_
                                                      (fun _ _ _ _ hf => False.elim hf)
                                                      (hrest7 m8 hm8'))
                                                  rintro ⟨fl2, ⟨⟩⟩ m9 ⟨R9, hm9, hQ9⟩
                                                  obtain ⟨mA, huA, mB, huB, hR⟩ := unwind_two_dh hm9
                                                  have h9 := hQ9 mB hR
                                                  by_cases hfl2 : fl2.sle 0#32 = true
                                                  · rw [ite_eq_left hfl2] at h9
                                                    sym => fsteps; ftactic =>
                                                      exact ⟨mA, huA, mB, huB, h9⟩
                                                  · rw [ite_eq_right hfl2] at h9
                                                    sym => fsteps_nogrp; ftactic =>
                                                      refine ⟨mA, huA, ?_⟩
                                                      sym => fsteps_nogrp; ftactic =>
                                                        refine ⟨mB, huB, ?_⟩
                                                        sym => fsteps_nogrp; ftactic => exact h9
                                              · rw [ite_eq_left hch] at h7
                                                sym => fsteps_nogrp; ftactic =>
                                                  refine wpRoInd_call_m hFailClosed
                                                    (hFailClosedMono _ _ _ _ _ _ ?_
                                                      (fun _ _ _ _ hf => False.elim hf) h7)
                                                  rintro ⟨⟩ m8 ⟨ssl8, R8, hm8, hQ8⟩
                                                  sym => fsteps; ftactic =>
                                                    rename_i mEnd hmEnd
                                                    let sslE := { ssl8 with err_code := 80#32 }
                                                    obtain ⟨mA, huA, mB, huB, hR⟩ :=
                                                      unwind_two_dh (by
                                                        dsimp only [sslE, BSSL_SSL.At]
                                                        framecalc using hmEnd :
                                                          (region chLenPtr 8 ⋆ region sidPtr 32 ⋆
                                                            (Eq (sslE.At sslPtr) ⋆ R8)) mEnd)
                                                    exact ⟨mA, huA, mB, huB, hQ8 mB hR⟩
                    · rw [ite_eq_right hiq] at hrest1
                      have hiq' : BitVec.setWidth 32 ssl1.init_flight_queued ≠ 0#32 :=
                        (bv8_zext32_ne_zero _).mpr hiq
                      sym => fsteps; ftactic => exact hrest1

-- preflight: allow-maxhb: multi-flight client/server BIO handshake state-machine WP proof
set_option maxHeartbeats 1200000 in
/-- Server-mode (`mode_set ≠ 0, ≠ 1`) path of `bssl_ssl_do_handshake`. -/
private theorem do_handshake_server_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {flushSpec : Spec [i64] [i32]} {randNzSpec : Spec [i64, i64, i64] [i32]}
    {randSrvSpec : Spec [i64, i64] [i32]} {failClosedSpec : Spec [i64, i32] []}
    {readNextSpec : Spec [i64, i8, i64] [i32]}
    {srvStepSpec : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    {consumeSpec : Spec [i64, i64] []}
    (hFlush : Γ.Has "ssl_flush_write_buf" flushSpec) (hFlushMono : flushSpec.Mono)
    (hRandNz : Γ.Has "ssl_rand_bytes_nonzero" randNzSpec) (hRandNzMono : randNzSpec.Mono)
    (hRandSrv : Γ.Has "ssl_rand_server_random" randSrvSpec) (hRandSrvMono : randSrvSpec.Mono)
    (hFailClosed : Γ.Has "bssl_tls13_fail_closed" failClosedSpec)
    (hFailClosedMono : failClosedSpec.Mono)
    (hReadNext : Γ.Has "ssl_read_next_record" readNextSpec) (hReadNextMono : readNextSpec.Mono)
    (hSrvStep : Γ.Has "bssl_tls13_server_step_cap" srvStepSpec) (hSrvStepMono : srvStepSpec.Mono)
    (hConsume : Γ.Has "sl_consume_read_buf" consumeSpec) (hConsumeMono : consumeSpec.Mono)
    (sslPtr : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (hs0 : sslPtr ≠ 0#64) (ssl : BSSL_SSL) (R : Mem 64 → Prop)
    (hm : (Eq (ssl.At sslPtr) ⋆ R) m) (hm0 : ssl.mode_set ≠ 0#8) (hmodeNe1 : ssl.mode_set ≠ 1#8)
    (hd0 : ssl.srv.hs.dead = 0#8) (hec0 : ssl.err_code = 0#32)
    (hrest :
      let ssl0 := { ssl with rwstate := 0#32 }
      ∀ m0, (Eq (ssl0.At sslPtr) ⋆ R) m0 →
        flushSpec (sslPtr, ()) m0
          (fun (fl, ()) m1 =>
            if fl.sle 0#32 then Q (fl, ()) m1
            else
              ∃ (ssl1 : BSSL_SSL) (R1 : Mem 64 → Prop),
                (Eq (ssl1.At sslPtr) ⋆ R1) m1 ∧ ssl1.mode_set = ssl.mode_set ∧
                doHsServerPostFlush flushSpec randNzSpec randSrvSpec failClosedSpec
                  readNextSpec srvStepSpec consumeSpec sslPtr Q ssl1 R1 m1)
          (fun _ _ _ _ => False)) :
    Func.wpRoInd ro Γ Ψ bssl_ssl_do_handshake_body (sslPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_ssl_do_handshake_body]
  have hm0' : BitVec.setWidth 32 ssl.mode_set ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hm0
  have hd0' : BitVec.setWidth 32 ssl.srv.hs.dead = 0#32 := by rw [hd0]; decide
  sym =>
    fsteps_nogrp; ftactic =>
      rename_i m0 hm0s _
      let ssl0 := { ssl with rwstate := 0#32 }
      have hm0' : (Eq (ssl0.At sslPtr) ⋆ R) m0 := by
        dsimp only [ssl0, BSSL_SSL.At]; framecalc using hm0s
      refine wpRoInd_call_m hFlush
        (hFlushMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) (hrest m0 hm0'))
      rintro ⟨fl, ⟨⟩⟩ m1 h1; dsimp only at h1
      by_cases hfl : fl.sle 0#32 = true
      · rw [ite_eq_left hfl] at h1; sym => fsteps
      · rw [ite_eq_right hfl] at h1; rcases h1 with ⟨ssl1, R1, hm1, hmEq, hrest1⟩
        dsimp only [doHsServerPostFlush] at hrest1
        have hcli' : BitVec.setWidth 32 ssl1.mode_set ≠ 1#32 :=
          fun h => hmodeNe1 (hmEq ▸ (bv8_zext32_eq_1_dh _).mp h)
        by_cases hdoneS : ssl1.srv.srv_state = 5#32
        · rw [ite_eq_left hdoneS] at hrest1; sym => fsteps; ftactic => framecalc
        · rw [ite_eq_right hdoneS] at hrest1
          sym =>
            fstep; ftactic =>
              refine FC.Head.head_wpRoInd_jnz rfl (fun h => absurd h hfl) fun _ => ?_
              sym =>
                fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                ftactic =>
                  refine FC.Head.wpRoInd_join_group (ts := [])
                    (fun () mL0 =>
                      ∃ n, doHsServerLoopInv flushSpec readNextSpec srvStepSpec
                        consumeSpec sslPtr Q n mL0) ?_ ?_
                  · rintro _ ⟨⟩ mL0 ⟨n0, hinv0⟩
                    refine aead_wpRoInd_loop1 (ts := [i32])
                      (fun k _ ml => doHsServerLoopInv flushSpec readNextSpec srvStepSpec
                        consumeSpec sslPtr Q k ml) ?_ ?_
                    · rintro JL k ⟨curFl, ⟨⟩⟩ ml ih hinvK
                      cases k with
                      | zero =>
                        rcases hinvK with ⟨sslL, RL, hst5, hml, hQend⟩
                        sym => fsteps; ftactic => framecalc
                      | succ k' =>
                        rcases hinvK with ⟨sslL, RL, hml, hstep⟩
                        by_cases hst5 : sslL.srv.srv_state = 5#32
                        · rw [ite_eq_left hst5] at hstep; sym => fsteps; ftactic => framecalc
                        · rw [ite_eq_right hst5] at hstep
                          let ap32 : BitVec 32 :=
                            if sslL.srv.srv_state = 0#32 ∨ sslL.srv.srv_state = 1#32 then 1#32
                            else 0#32
                          have hapT : BitVec.setWidth 8 ap32 =
                              if sslL.srv.srv_state = 0#32 ∨ sslL.srv.srv_state = 1#32 then 1#8
                              else 0#8 := by dsimp only [ap32]; split <;> decide
                          sym =>
                            fstep; fstep; fstep; fstep; ftactic =>
                              refine FC.Head.wpRoInd_join_group (ts := [i32])
                                (fun (apV, ()) mAp => apV = ap32 ∧ mAp = ml) ?_ ?_
                              · rintro _ ⟨apV, ⟨⟩⟩ mAp ⟨rfl, hmApEq⟩
                                subst hmApEq
                                sym =>
                                  fstep; ftactic =>
                                    refine FC.Head.head_wpRoInd_stackalloc hml
                                      ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                                    intro rlenPtr segR _ hRL _ mS hmS doneR hdoneR
                                    have haddrR : rlenPtr + BitVec.signExtend 64 (0 : BitVec 32) *
                                        (8 : BitVec 64) = rlenPtr := by simp
                                    sym =>
                                      fsteps_nogrp; ftactic =>
                                        rename_i mS1 hmS1
                                        have hmS1' : (cell64 rlenPtr 0#64 ⋆
                                            Eq (sslL.At sslPtr) ⋆ RL) mS1 := by
                                          dsimp only [BSSL_SSL.At]; framecalc using hmS1
                                        refine wpRoInd_call_m hReadNext
                                          (hReadNextMono _ _ _ _ _ _ ?_
                                            (fun _ _ _ _ hf => False.elim hf)
                                            (by dsimp only [vals, Arg.val]; rw [haddrR, hapT]
                                                exact hstep rlenPtr mS1 hmS1'))
                                        rintro ⟨rr, ⟨⟩⟩ m2 h2; dsimp only at h2
                                        by_cases hrr : rr.sle 0#32 = true
                                        · rw [ite_eq_left hrr] at h2
                                          rcases h2 with ⟨R2, hm2, hQ2⟩
                                          obtain ⟨mR, hUnw, hR⟩ := unwind_slot_dh hm2
                                          sym => fsteps; ftactic => exact ⟨mR, hUnw, hQ2 mR hR⟩
                                        · rw [ite_eq_right hrr] at h2
                                          rcases h2 with ⟨rlen, ssl2, R2, hm2, hrest2⟩
                                          have hm2' : (cell64 (rlenPtr + BitVec.signExtend 64
                                              (0 : BitVec 32) * (8 : BitVec 64)) rlen ⋆
                                              Eq (ssl2.At sslPtr) ⋆ R2) m2 := by
                                            rw [haddrR]; exact hm2
                                          clear hm2
                                          sym =>
                                            fstep; ftactic =>
                                              refine FC.Head.head_wpRoInd_jnz rfl
                                                (fun h => absurd h hrr) fun _ => ?_
                                              refine FC.Head.head_wpRoInd_stackalloc hm2'
                                                ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                                              intro outLenPtr segO _ hOL _ mO hmO doneO hdoneO
                                              have haddrO : outLenPtr + BitVec.signExtend 64
                                                  (0 : BitVec 32) * (8 : BitVec 64) =
                                                  outLenPtr := by simp
                                              sym =>
                                                fsteps_nogrp; ftactic =>
                                                  rename_i mO1 hmO1
                                                  have hmO1' : (cell64 outLenPtr 0#64 ⋆
                                                      cell64 rlenPtr rlen ⋆ Eq (ssl2.At sslPtr) ⋆
                                                      R2) mO1 := by
                                                    rw [haddrR] at hmO1; dsimp only [BSSL_SSL.At]
                                                    framecalc using hmO1
                                                  refine wpRoInd_call_m hSrvStep
                                                    (hSrvStepMono _ _ _ _ _ _ ?_
                                                      (fun _ _ _ _ hf => False.elim hf)
                                                      (by dsimp only [vals, Arg.val]; rw [haddrO]
                                                          exact hrest2 outLenPtr mO1 hmO1'))
                                                  rintro ⟨rc, ⟨⟩⟩ m4 ⟨rlen4, R4, hm4, hCons⟩
                                                  rw [← haddrR] at hm4
                                                  sym =>
                                                    fsteps_nogrp; ftactic =>
                                                      refine wpRoInd_call_m hConsume
                                                        (hConsumeMono _ _ _ _ _ _ ?_
                                                          (fun _ _ _ _ hf => False.elim hf) hCons)
                                                      rintro ⟨⟩ m5 ⟨outLen, ssl5, R5, hm5, hrest5⟩
                                                      rw [← haddrO] at hm5
                                                      let ssl5' : BSSL_SSL :=
                                                        if outLen ≠ 0#64 then
                                                          { ssl5 with write_buf_off := 0#64,
                                                                      write_buf_len := outLen }
                                                        else ssl5
                                                      refine FC.Head.wpRoInd_join_group (ts := [])
                                                        (fun () m6 => (cell64 outLenPtr outLen ⋆
                                                          region rlenPtr 8 ⋆ Eq (ssl5'.At sslPtr) ⋆
                                                          R5) m6) ?_ ?_
                                                      · rintro _ ⟨⟩ m6 hm6
                                                        have hm6' : (cell64 (outLenPtr +
                                                            BitVec.signExtend 64 (0 : BitVec 32) *
                                                            (8 : BitVec 64)) outLen ⋆
                                                            region rlenPtr 8 ⋆ Eq (ssl5'.At sslPtr)
                                                            ⋆ R5) m6 := by rw [haddrO]; exact hm6
                                                        have h6 := hrest5 m6 hm6; clear hm6
                                                        by_cases hrcN : rc.slt 0#32 = true
                                                        · rw [ite_eq_left hrcN] at h6
                                                          sym =>
                                                            fsteps_nogrp; ftactic =>
                                                              refine wpRoInd_call_m hFlush
                                                                (hFlushMono _ _ _ _ _ _ ?_
                                                                  (fun _ _ _ _ hf => False.elim hf)
                                                                  h6)
                                                              rintro ⟨_, ⟨⟩⟩ m7 ⟨ssl7, R7, hm7, hQ7⟩
                                                              sym => fsteps; ftactic =>
                                                                rename_i m8 hm8
                                                                let sslE := { ssl7 with
                                                                  err_code := 0#32 - rc,
                                                                  read_shutdown := 2#8,
                                                                  write_shutdown := 2#8 }
                                                                obtain ⟨mA, huA, mB, huB, hR⟩ :=
                                                                  unwind_two_dh (by
                                                                    dsimp only [sslE, BSSL_SSL.At]
                                                                    framecalc using hm8 :
                                                                      (region outLenPtr 8 ⋆
                                                                        region rlenPtr 8 ⋆
                                                                        (Eq (sslE.At sslPtr) ⋆ R7))
                                                                        m8)
                                                                exact ⟨mA, huA, mB, huB, hQ7 mB hR⟩
                                                        · rw [ite_eq_right hrcN] at h6
                                                          by_cases ho0 : outLen = 0#64
                                                          · subst ho0
                                                            rw [ite_eq_right (by simp)] at h6
                                                            sym => fsteps_nogrp; ftactic =>
                                                              have hreg : (region outLenPtr 8 ⋆
                                                                  region rlenPtr 8 ⋆
                                                                  (Eq (ssl5'.At sslPtr) ⋆ R5))
                                                                  m6 := by
                                                                have h1 := cell64_to_reg8_dh (by
                                                                  rw [haddrO] at hm6'
                                                                  fperm hm6' : (cell64 outLenPtr
                                                                    0#64 ⋆ (region rlenPtr 8 ⋆
                                                                    (Eq (ssl5'.At sslPtr) ⋆ R5)))
                                                                    m6)
                                                                fperm h1
                                                              obtain ⟨mA, huA, mB, huB, hR⟩ :=
                                                                unwind_two_dh hreg
                                                              refine ⟨mA, huA, ?_⟩
                                                              sym => fsteps_nogrp; ftactic =>
                                                                refine ⟨mB, huB, ?_⟩
                                                                sym => fsteps_nogrp; ftactic =>
                                                                  exact ih k' (curFl, ()) mB
                                                                    (Nat.lt_succ_self _) (h6 mB hR)
                                                          · rw [ite_eq_left ho0] at h6
                                                            have hoPos : 0 < outLen.toNat :=
                                                              Classical.byContradiction fun h =>
                                                                ho0 (BitVec.eq_of_toNat_eq
                                                                  (by simp; omega))
                                                            sym => fsteps_nogrp; ftactic =>
                                                              refine wpRoInd_call_m hFlush
                                                                (hFlushMono _ _ _ _ _ _ ?_
                                                                  (fun _ _ _ _ hf => False.elim hf)
                                                                  h6)
                                                              rintro ⟨fl2, ⟨⟩⟩ m7 ⟨R7, hm7, hQ7⟩
                                                              obtain ⟨mA, huA, mB, huB, hR⟩ :=
                                                                unwind_two_dh hm7
                                                              have h7 := hQ7 mB hR
                                                              by_cases hfl2 : fl2.sle 0#32 = true
                                                              · rw [ite_eq_left hfl2] at h7
                                                                sym => fsteps; ftactic =>
                                                                  exact ⟨mA, huA, mB, huB, h7⟩
                                                              · rw [ite_eq_right hfl2] at h7
                                                                sym => fsteps_nogrp; ftactic =>
                                                                  refine ⟨mA, huA, ?_⟩
                                                                  sym => fsteps_nogrp; ftactic =>
                                                                    refine ⟨mB, huB, ?_⟩
                                                                    sym => fsteps_nogrp; ftactic =>
                                                                      exact ih k' (fl2, ()) mB
                                                                        (Nat.lt_succ_self _) h7
                                                      · intro Jw hJw
                                                        by_cases ho0 : outLen = 0#64
                                                        · subst ho0; sym => fsteps_nogrp; ftactic =>
                                                            rw [haddrO] at hm5
                                                            dsimp only [ssl5']
                                                            rw [ite_eq_right (by simp)]; exact hm5
                                                        · have hoPos : 0 < outLen.toNat :=
                                                            Classical.byContradiction fun h =>
                                                              ho0 (BitVec.eq_of_toNat_eq
                                                                (by simp; omega))
                                                          sym => fsteps_nogrp; ftactic =>
                                                            rename_i m6 hm6; rw [haddrO] at hm6
                                                            have hssl5 : ssl5' = { ssl5 with
                                                                write_buf_off := 0#64,
                                                                write_buf_len := outLen } := by
                                                              dsimp only [ssl5']
                                                              rw [ite_eq_left ho0]
                                                            rw [hssl5]; framecalc using hm6
                              · intro Jap hJap
                                by_cases h0 : sslL.srv.srv_state = 0#32
                                · sym => fsteps; ftactic =>
                                    exact ⟨by dsimp only [ap32]; rw [ite_eq_left (Or.inl h0)]; rfl,
                                      rfl⟩
                                · by_cases h1s : sslL.srv.srv_state = 1#32
                                  · sym => fsteps; ftactic =>
                                      exact ⟨by dsimp only [ap32]; rw [ite_eq_left (Or.inr h1s)];
                                                rfl, rfl⟩
                                  · sym => fsteps; ftactic =>
                                      exact ⟨by dsimp only [ap32]
                                                rw [ite_eq_right (by rintro (h | h) <;>
                                                  contradiction)]; rfl, rfl⟩
                    · intro JL hJL; sym => fsteps_nogrp; ftactic => exact hJL n0 (fl, ()) mL0 hinv0
                  · intro Jinit hJinit
                    by_cases hiq : ssl1.init_flight_queued = 0#8
                    · rw [ite_eq_left hiq] at hrest1
                      have hiq' : BitVec.setWidth 32 ssl1.init_flight_queued = 0#32 := by
                        rw [hiq]; decide
                      have hadd01 (p : BitVec 64) :
                          p + BitVec.signExtend 64 (0 : BitVec 32) = p := by simp
                      sym =>
                        fsteps_nogrp; ftactic =>
                          have hSrvFail : ∀ mf,
                              failClosedSpec (sslPtr, 80#32, ()) mf
                                (fun () mfc => ∃ (sslF : BSSL_SSL) (Rfc : Mem 64 → Prop),
                                  (Eq (sslF.At sslPtr) ⋆ Rfc) mfc ∧
                                  let sslE := { sslF with
                                    srv := { sslF.srv with srv_state := 255#32 },
                                    err_code := 80#32 }
                                  ∀ mEnd, (Eq (sslE.At sslPtr) ⋆ Rfc) mEnd → Q (-1#32, ()) mEnd)
                                (fun _ _ _ _ => False) → J () mf := by
                            intro mf hfc; apply hJ () mf
                            refine wpRoInd_call_m hFailClosed
                              (hFailClosedMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) hfc)
                            rintro ⟨⟩ mfc ⟨sslF, Rfc, hmfc, hQend⟩
                            sym => fsteps; ftactic => framecalc
                          refine wpRoInd_call_m hRandSrv
                            (hRandSrvMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf)
                              (by dsimp only [vals, Arg.val]; rw [hadd01]; exact hrest1))
                          rintro ⟨r1, ⟨⟩⟩ m2 h2
                          by_cases hr1 : r1 = 0#32
                          · subst hr1; rw [ite_eq_left rfl] at h2
                            sym => fstep; fstep; ftactic =>
                              exact FC.Head.head_wpRoInd_jump rfl rfl (hSrvFail m2 h2)
                          · rw [ite_eq_right hr1] at h2
                            sym => fsteps_nogrp; ftactic =>
                              refine wpRoInd_call_m hRandNz
                                (hRandNzMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf)
                                  (by dsimp only [vals, Arg.val]; rw [hadd01]; exact h2))
                              rintro ⟨r2, ⟨⟩⟩ m3 h3
                              by_cases hr2 : r2 = 0#32
                              · subst hr2; rw [ite_eq_left rfl] at h3
                                sym => fstep; fstep; ftactic =>
                                  exact FC.Head.head_wpRoInd_jump rfl rfl (hSrvFail m3 h3)
                              · rw [ite_eq_right hr2] at h3
                                rcases h3 with ⟨ssl3, R3, hm3, hrest3⟩
                                sym => fsteps_nogrp; ftactic =>
                                  rename_i m4 hm4
                                  let ssl4 := { ssl3 with init_flight_queued := 1#8 }
                                  have hm4' : (Eq (ssl4.At sslPtr) ⋆ R3) m4 := by
                                    dsimp only [ssl4, BSSL_SSL.At]; framecalc using hm4
                                  exact hrest3 m4 hm4'
                    · rw [ite_eq_right hiq] at hrest1
                      have hiq' : BitVec.setWidth 32 ssl1.init_flight_queued ≠ 0#32 :=
                        (bv8_zext32_ne_zero _).mpr hiq
                      sym => fsteps; ftactic => exact hrest1

set_option maxHeartbeats 600000 in
/-- WP soundness proof for `bssl_ssl_do_handshake` against `bsslSslDoHandshakeDirectSpec`. -/
public theorem bssl_ssl_do_handshake_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {flushSpec : Spec [i64] [i32]} {randNzSpec : Spec [i64, i64, i64] [i32]}
    {randSrvSpec : Spec [i64, i64] [i32]} {failClosedSpec : Spec [i64, i32] []}
    {buildChSpec : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    {readNextSpec : Spec [i64, i8, i64] [i32]}
    {cliRecvSpec : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    {srvStepSpec : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    {consumeSpec : Spec [i64, i64] []}
    (hFlush : Γ.Has "ssl_flush_write_buf" flushSpec) (hFlushMono : flushSpec.Mono)
    (hRandNz : Γ.Has "ssl_rand_bytes_nonzero" randNzSpec) (hRandNzMono : randNzSpec.Mono)
    (hRandSrv : Γ.Has "ssl_rand_server_random" randSrvSpec) (hRandSrvMono : randSrvSpec.Mono)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hFailClosed : Γ.Has "bssl_tls13_fail_closed" failClosedSpec)
    (hFailClosedMono : failClosedSpec.Mono)
    (hBuildCh : Γ.Has "bssl_tls13_build_client_hello_rec" buildChSpec)
    (hBuildChMono : buildChSpec.Mono)
    (hReadNext : Γ.Has "ssl_read_next_record" readNextSpec) (hReadNextMono : readNextSpec.Mono)
    (hCliRecv : Γ.Has "bssl_tls13_client_recv_record_cap" cliRecvSpec)
    (hCliRecvMono : cliRecvSpec.Mono)
    (hSrvStep : Γ.Has "bssl_tls13_server_step_cap" srvStepSpec) (hSrvStepMono : srvStepSpec.Mono)
    (hConsume : Γ.Has "sl_consume_read_buf" consumeSpec) (hConsumeMono : consumeSpec.Mono) :
    ∀ xs m Q X,
      bsslSslDoHandshakeDirectSpec flushSpec randNzSpec randSrvSpec failClosedSpec
        buildChSpec readNextSpec cliRecvSpec srvStepSpec consumeSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_ssl_do_handshake_body xs m Q X := by
  rintro ⟨sslPtr, ⟨⟩⟩ m Q X hpre
  dsimp only [bsslSslDoHandshakeDirectSpec] at hpre
  by_cases hs0 : sslPtr = 0#64
  · subst hs0; rw [ite_eq_left rfl] at hpre
    dsimp only [Func.wpRoInd, bssl_ssl_do_handshake_body]; sym => fsteps
  · rw [ite_eq_right hs0] at hpre; rcases hpre with ⟨ssl, R, hm, hrest⟩
    by_cases hm0 : ssl.mode_set = 0#8
    · rw [ite_eq_left hm0] at hrest
      dsimp only [Func.wpRoInd, bssl_ssl_do_handshake_body]
      have hm0' : BitVec.setWidth 32 ssl.mode_set = 0#32 := by rw [hm0]; decide
      sym => fsteps
    · rw [ite_eq_right hm0] at hrest
      by_cases hdead : ssl.srv.hs.dead ≠ 0#8 ∨ ssl.err_code ≠ 0#32
      · rw [ite_eq_left hdead] at hrest
        exact do_handshake_dead_wp ro Γ Ψ sslPtr m Q X hs0 ssl R hm hm0 hdead hrest
      · rw [ite_eq_right hdead] at hrest
        have hd0 : ssl.srv.hs.dead = 0#8 := Classical.byContradiction fun h => hdead (Or.inl h)
        have hec0 : ssl.err_code = 0#32 := Classical.byContradiction fun h => hdead (Or.inr h)
        by_cases hcli : ssl.mode_set = 1#8
        · simp only [ite_eq_left hcli] at hrest
          exact do_handshake_client_wp ro Γ Ψ hFlush hFlushMono hRandNz hRandNzMono hMemzero
            hFailClosed hFailClosedMono hBuildCh hBuildChMono hReadNext hReadNextMono hCliRecv
            hCliRecvMono hConsume hConsumeMono sslPtr m Q X hs0 ssl R hm hcli hd0 hec0 hrest
        · simp only [ite_eq_right hcli] at hrest
          exact do_handshake_server_wp ro Γ Ψ hFlush hFlushMono hRandNz hRandNzMono hRandSrv
            hRandSrvMono hFailClosed hFailClosedMono hReadNext hReadNextMono hSrvStep hSrvStepMono
            hConsume hConsumeMono sslPtr m Q X hs0 ssl R hm hm0 hcli hd0 hec0 hrest

#assert_std3 bssl_ssl_do_handshake_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
