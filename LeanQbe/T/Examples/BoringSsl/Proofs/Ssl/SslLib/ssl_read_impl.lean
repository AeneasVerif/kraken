/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib.ssl_read_impl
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
# FrameCalc V2.9 WP Proof of `ssl_read_impl` (TLS 1.3 Post-Handshake Record Loop)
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

private theorem bv8_zext32_eq_1_ri (b : BitVec 8) :
    (BitVec.setWidth 32 b = 1#32) ↔ (b = 1#8) := by revert b; decide

private theorem bv8_zext32_eq_2_ri (b : BitVec 8) :
    (BitVec.setWidth 32 b = 2#32) ↔ (b = 2#8) := by revert b; decide

private theorem unwind_slot_ri {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p n ⋆ R) m) : ∃ mRest, (Eq mRest ⋆ region p n) m ∧ R mRest := by
  have hc : (R ⋆ region p n) m := by fperm h
  obtain ⟨mRest, mSlot, hu, hd, hR, hS⟩ := sep_iff.mp hc
  exact ⟨mRest, sep_iff.mpr ⟨mRest, mSlot, hu, hd, rfl, hS⟩, hR⟩

private theorem unwind_two_ri {p1 p2 : BitVec 64} {n1 n2 : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p1 n1 ⋆ region p2 n2 ⋆ R) m) :
    ∃ m1, (Eq m1 ⋆ region p1 n1) m ∧ ∃ m2, (Eq m2 ⋆ region p2 n2) m1 ∧ R m2 := by
  have h1 : (region p1 n1 ⋆ (region p2 n2 ⋆ R)) m := by fperm h
  obtain ⟨m1, hu1, hm1⟩ := unwind_slot_ri h1
  obtain ⟨m2, hu2, hR⟩ := unwind_slot_ri hm1
  exact ⟨m1, hu1, m2, hu2, hR⟩

private theorem unwind_c64_r8_ri {p1 p2 v1 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p1 v1 ⋆ region p2 8 ⋆ R) m) :
    ∃ m1, (Eq m1 ⋆ region p1 8) m ∧ ∃ m2, (Eq m2 ⋆ region p2 8) m1 ∧ R m2 := by
  have h1 : (cell64 p1 v1 ⋆ (region p2 8 ⋆ R)) m := by fperm h
  have h2 : (region p1 8 ⋆ (region p2 8 ⋆ R)) m :=
    sep_mono (fun _ hx => ⟨Int.toBytes 8 v1.toInt, Int.toBytes_length 8 _, hx.symm⟩) h1
  exact unwind_two_ri (by fperm h2)

private theorem bsslMemcpyU8Spec_mono_ri (ro : RoState) : (bsslMemcpyU8Spec ro).Mono := by
  intro a m Q1 Q2 X1 X2 hQ _ h
  rcases h with ⟨h0, hq⟩ | ⟨hself, hreg, hq⟩ | ⟨bs, R, hlen, hm, hsrc, hcont⟩
  · exact Or.inl ⟨h0, hQ _ _ hq⟩
  · exact Or.inr (Or.inl ⟨hself, hreg, hQ _ _ hq⟩)
  · exact Or.inr (Or.inr ⟨bs, R, hlen, hm, hsrc, fun m' hm' => hQ _ _ (hcont m' hm')⟩)

private theorem bsslMemzeroU8Spec_mono_ri : bsslMemzeroU8Spec.Mono := by
  intro a m Q1 Q2 X1 X2 hQ _ ⟨R, hm, hcont⟩
  exact ⟨R, hm, fun m' hm' => hQ _ _ (hcont m' hm')⟩

private theorem bv64_ne_zero_toNat_pos_ri {x : BitVec 64} (h : x ≠ 0#64) : 0 < x.toNat :=
  Classical.byContradiction fun hn => h (BitVec.eq_of_toNat_eq (by simp; omega))

private theorem bv64_gt_of_not_ule_ri {a b : BitVec 64} (h : ¬a.ule b = true) :
    b.toNat < a.toNat := by
  simp only [BitVec.ule, decide_eq_true_eq] at h; omega

private theorem bv64_le_of_not_ult_ri {a b : BitVec 64} (h : ¬a.ult b = true) :
    b.toNat ≤ a.toNat := by
  simp only [BitVec.ult, decide_eq_true_eq] at h; omega

/-- Invalid-config (`mode_set = 0 ∨ app_buf = 0 ∨ app_buf_cap = 0`) path of `ssl_read_impl`. -/
private theorem ssl_read_impl_bad_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (sslPtr : BitVec 64) (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (ssl : BSSL_SSL) (R : Mem 64 → Prop) (hm : (Eq (ssl.At sslPtr) ⋆ R) m)
    (hbad : ssl.mode_set = 0#8 ∨ ssl.app_buf = 0#64 ∨ ssl.app_buf_cap = 0#64)
    (hQ : ∀ m0, (Eq (({ ssl with rwstate := 0#32, err_code := 80#32 }).At sslPtr) ⋆ R) m0 →
      Q (-1#32, ()) m0) :
    Func.wpRoInd ro Γ Ψ ssl_read_impl_body (sslPtr, ()) m Q X := by
  dsimp only [Func.wpRoInd, ssl_read_impl_body]
  by_cases hm0 : ssl.mode_set = 0#8
  · have hm0' : BitVec.setWidth 32 ssl.mode_set = 0#32 := by rw [hm0]; decide
    sym => fsteps; ftactic => framecalc
  · have hm0' : BitVec.setWidth 32 ssl.mode_set ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hm0
    by_cases hab : ssl.app_buf = 0#64
    · sym => fsteps; ftactic => framecalc
    · have hcap : ssl.app_buf_cap = 0#64 := by
        rcases hbad with h | h | h
        · exact absurd h hm0
        · exact absurd h hab
        · exact h
      sym => fsteps; ftactic => framecalc

-- preflight: allow-maxhb: arbitrary-chunk BIO read/peek record-drain loop WP proof
set_option maxHeartbeats 2400000 in
/-- WP soundness proof for `ssl_read_impl` against `sslReadImplDirectSpec`. -/
public theorem ssl_read_impl_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {flushSpec : Spec [i64] [i32]} {doHsSpec : Spec [i64] [i32]}
    {readNextSpec : Spec [i64, i8, i64] [i32]}
    {appRecvSpec : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    {consumeSpec : Spec [i64, i64] []}
    (hInInit : Γ.Has "bssl_ssl_in_init" bsslSslInInitSpec)
    (hFlush : Γ.Has "ssl_flush_write_buf" flushSpec) (hFlushMono : flushSpec.Mono)
    (hDoHs : Γ.Has "bssl_ssl_do_handshake" doHsSpec) (hDoHsMono : doHsSpec.Mono)
    (hReadNext : Γ.Has "ssl_read_next_record" readNextSpec) (hReadNextMono : readNextSpec.Mono)
    (hAppRecv : Γ.Has "bssl_tls13_app_recv_record_cap" appRecvSpec)
    (hAppRecvMono : appRecvSpec.Mono)
    (hConsume : Γ.Has "sl_consume_read_buf" consumeSpec) (hConsumeMono : consumeSpec.Mono)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ xs m Q X,
      sslReadImplDirectSpec ro flushSpec doHsSpec readNextSpec appRecvSpec consumeSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ ssl_read_impl_body xs m Q X := by
  rintro ⟨sslPtr, ⟨⟩⟩ m Q X ⟨hs0, ssl, R, hm, hrest⟩
  by_cases hbad : ssl.mode_set = 0#8 ∨ ssl.app_buf = 0#64 ∨ ssl.app_buf_cap = 0#64
  · rw [ite_eq_left hbad] at hrest
    exact ssl_read_impl_bad_wp ro Γ Ψ sslPtr m Q X ssl R hm hbad hrest
  · rw [ite_eq_right hbad] at hrest
    have hmNe' : BitVec.setWidth 32 ssl.mode_set ≠ 0#32 :=
      (bv8_zext32_ne_zero _).mpr fun h => hbad (Or.inl h)
    have habNe : ssl.app_buf ≠ 0#64 := fun h => hbad (Or.inr (Or.inl h))
    have hcapNe : ssl.app_buf_cap ≠ 0#64 := fun h => hbad (Or.inr (Or.inr h))
    dsimp only [Func.wpRoInd, ssl_read_impl_body]
    sym => fsteps_nogrp; ftactic =>
      rename_i m0 hm0s _ _
      let ssl0 := { ssl with rwstate := 0#32 }
      have hm0' : (Eq (ssl0.At sslPtr) ⋆ R) m0 := by
        dsimp only [ssl0, BSSL_SSL.At]; framecalc using hm0s
      rcases hrest m0 hm0' with ⟨n0, hinv0⟩
      refine aead_wpRoInd_loop1 (ts := []) (fun k _ ml => sslReadImplLoopInv ro flushSpec doHsSpec
        readNextSpec appRecvSpec consumeSpec sslPtr Q k ml) ?_ ?_
      · rintro JL k ⟨⟩ ml ih hinvK
        cases k with
        | zero =>
          rcases hinvK with ⟨sslL, RL, hlt, hml, hQend⟩
          have : sslL.app_buf_off.toNat < sslL.app_buf_len.toNat := by simpa [BitVec.ult] using hlt
          sym => fsteps
        | succ k' =>
          rcases hinvK with ⟨sslL, RL, hml, hstep⟩
          by_cases hlt : sslL.app_buf_off.ult sslL.app_buf_len = true
          · rw [ite_eq_left hlt] at hstep
            have : sslL.app_buf_off.toNat < sslL.app_buf_len.toNat := by
              simpa [BitVec.ult] using hlt
            sym => fsteps
          · rw [ite_eq_right hlt] at hstep
            have := bv64_le_of_not_ult_ri hlt
            sym => fsteps_nogrp; ftactic =>
              rename_i mL0 hmL0
              let sslL0 := { sslL with app_buf_off := 0#64, app_buf_len := 0#64 }
              have hmL0' : (Eq (sslL0.At sslPtr) ⋆ RL) mL0 := by
                dsimp only [sslL0, BSSL_SSL.At]; framecalc using hmL0
              refine wpRoInd_call_m hFlush
                (hFlushMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) (hstep mL0 hmL0'))
              rintro ⟨fl, ⟨⟩⟩ m1 h1; dsimp only at h1
              by_cases hfl : fl.sle 0#32 = true
              · rw [ite_eq_left hfl] at h1; sym => fsteps
              · rw [ite_eq_right hfl] at h1; rcases h1 with ⟨ssl1, R1, hm1, hrest1⟩
                sym => fstep; ftactic =>
                  refine FC.Head.head_wpRoInd_jnz rfl (fun h => absurd h hfl) fun _ => ?_
                  refine FC.Head.wpRoInd_join_group (ts := []) (fun () m2 =>
                    sslReadImplPostHs ro flushSpec readNextSpec appRecvSpec consumeSpec sslPtr Q
                      (sslReadImplLoopInv ro flushSpec doHsSpec readNextSpec appRecvSpec
                        consumeSpec sslPtr Q k') m2) ?_ ?_
                  · rintro _ ⟨⟩ m2 ⟨ssl2, R2, hm2, hrest2⟩
                    by_cases hrs1 : ssl2.read_shutdown = 1#8
                    · rw [ite_eq_left hrs1] at hrest2
                      have := (bv8_zext32_eq_1_ri _).mpr hrs1
                      sym => fsteps; ftactic => framecalc
                    · rw [ite_eq_right hrs1] at hrest2
                      have hrs1' : BitVec.setWidth 32 ssl2.read_shutdown ≠ 1#32 :=
                        fun h => hrs1 ((bv8_zext32_eq_1_ri _).mp h)
                      by_cases hdead : ssl2.read_shutdown = 2#8 ∨ ssl2.srv.hs.dead ≠ 0#8
                      · rw [ite_eq_left hdead] at hrest2
                        by_cases hec0 : ssl2.err_code = 0#32
                        · rw [ite_eq_left hec0] at hrest2
                          by_cases hrs2 : ssl2.read_shutdown = 2#8
                          · have := (bv8_zext32_eq_2_ri _).mpr hrs2
                            sym => fsteps; ftactic => framecalc
                          · have : BitVec.setWidth 32 ssl2.read_shutdown ≠ 2#32 :=
                              fun h => hrs2 ((bv8_zext32_eq_2_ri _).mp h)
                            have := (bv8_zext32_ne_zero _).mpr (hdead.resolve_left hrs2)
                            sym => fsteps; ftactic => framecalc
                        · rw [ite_eq_right hec0] at hrest2
                          by_cases hrs2 : ssl2.read_shutdown = 2#8
                          · have := (bv8_zext32_eq_2_ri _).mpr hrs2
                            sym => fsteps; ftactic => framecalc
                          · have : BitVec.setWidth 32 ssl2.read_shutdown ≠ 2#32 :=
                              fun h => hrs2 ((bv8_zext32_eq_2_ri _).mp h)
                            have := (bv8_zext32_ne_zero _).mpr (hdead.resolve_left hrs2)
                            sym => fsteps; ftactic => framecalc
                      · rw [ite_eq_right hdead] at hrest2
                        have hrs2' : BitVec.setWidth 32 ssl2.read_shutdown ≠ 2#32 :=
                          fun h => hdead (Or.inl ((bv8_zext32_eq_2_ri _).mp h))
                        have hd0 : ssl2.srv.hs.dead = 0#8 :=
                          Classical.byContradiction fun h => hdead (Or.inr h)
                        have hd0' : BitVec.setWidth 32 ssl2.srv.hs.dead = 0#32 := by
                          rw [hd0]; decide
                        sym =>
                          fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                          fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                          ftactic =>
                            refine FC.Head.head_wpRoInd_stackalloc hm2
                              ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                            intro rlenPtr segR _ hRL _ mS hmS doneR hdoneR
                            have haddrR : rlenPtr + BitVec.signExtend 64 (0 : BitVec 32) *
                                (8 : BitVec 64) = rlenPtr := by simp
                            sym => fsteps_nogrp; ftactic =>
                              rename_i mS1 hmS1
                              have hmS1' : (cell64 rlenPtr 0#64 ⋆
                                  Eq (ssl2.At sslPtr) ⋆ R2) mS1 := by
                                dsimp only [BSSL_SSL.At]; framecalc using hmS1
                              refine wpRoInd_call_m hReadNext
                                (hReadNextMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf)
                                  (by dsimp only [vals, Arg.val]; rw [haddrR]
                                      exact hrest2 rlenPtr mS1 hmS1'))
                              rintro ⟨rr, ⟨⟩⟩ m4 h4; dsimp only at h4
                              by_cases hrr : rr.sle 0#32 = true
                              · rw [ite_eq_left hrr] at h4; rcases h4 with ⟨R4, hm4, hQ4⟩
                                obtain ⟨mRest, hUnw, hR⟩ := unwind_slot_ri hm4
                                sym => fsteps; ftactic => exact ⟨mRest, hUnw, hQ4 mRest hR⟩
                              · rw [ite_eq_right hrr] at h4
                                rcases h4 with ⟨rlen, ssl4, R4, hm4, hrest4⟩
                                rw [← haddrR] at hm4
                                sym => fstep; ftactic =>
                                  refine FC.Head.head_wpRoInd_jnz rfl (fun h => absurd h hrr)
                                    fun _ => ?_
                                  refine FC.Head.head_wpRoInd_stackalloc hm4
                                    ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                                  intro outLenPtr segO _ hOL _ mO hmO doneO hdoneO
                                  have haddrO : outLenPtr + BitVec.signExtend 64 (0 : BitVec 32) *
                                      (8 : BitVec 64) = outLenPtr := by simp
                                  sym => fsteps_nogrp; ftactic =>
                                    rename_i mO1 hmO1
                                    have hmO1' : (cell64 outLenPtr 0#64 ⋆ cell64 rlenPtr rlen ⋆
                                        Eq (ssl4.At sslPtr) ⋆ R4) mO1 := by
                                      rw [haddrR] at hmO1; dsimp only [BSSL_SSL.At]
                                      framecalc using hmO1
                                    refine wpRoInd_call_m hAppRecv
                                      (hAppRecvMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf)
                                        (by dsimp only [vals, Arg.val]; rw [haddrO]
                                            exact hrest4 outLenPtr mO1 hmO1'))
                                    rintro ⟨rc, ⟨⟩⟩ m6 ⟨rlen6, R6, hm6, hCons⟩
                                    rw [← haddrR] at hm6
                                    sym => fsteps_nogrp; ftactic =>
                                      refine wpRoInd_call_m hConsume
                                        (hConsumeMono _ _ _ _ _ _ ?_
                                          (fun _ _ _ _ hf => False.elim hf) hCons)
                                      rintro ⟨⟩ m7 h7
                                      by_cases hrc0 : rc = 0#32
                                      · subst hrc0; rw [ite_eq_left rfl] at h7
                                        rcases h7 with ⟨ssl7, R7, hm7, hQ7⟩
                                        sym => fsteps; ftactic =>
                                          rename_i m8 hm8
                                          let sslZ := { ssl7 with
                                            read_shutdown := 1#8, rwstate := 6#32 }
                                          obtain ⟨mA, huA, mB, huB, hR⟩ := unwind_two_ri (by
                                            dsimp only [sslZ, BSSL_SSL.At]; framecalc using hm8 :
                                              (region outLenPtr 8 ⋆ region rlenPtr 8 ⋆
                                                (Eq (sslZ.At sslPtr) ⋆ R7)) m8)
                                          exact ⟨mA, huA, mB, huB, hQ7 mB hR⟩
                                      · rw [ite_eq_right hrc0] at h7
                                        by_cases hrcN : rc.slt 0#32 = true
                                        · rw [ite_eq_left hrcN] at h7
                                          rcases h7 with ⟨outLen, ssl7, R7, hm7, h7⟩
                                          rw [← haddrO] at hm7
                                          sym => fstep; ftactic =>
                                            refine FC.Head.head_wpRoInd_jnz rfl
                                              (fun h => by simp [Arg.val, hrc0] at h) fun _ => ?_
                                            sym => fstep; ftactic =>
                                              refine FC.Head.head_wpRoInd_jnz rfl (fun _ => ?_)
                                                (fun h => by simp [Arg.val, hrcN] at h)
                                              refine FC.Head.wpRoInd_join_group (ts := [])
                                                (fun () mf => ∃ (sslf : BSSL_SSL)
                                                  (Rf : Mem 64 → Prop),
                                                  (region outLenPtr 8 ⋆ region rlenPtr 8 ⋆
                                                    Eq (sslf.At sslPtr) ⋆ Rf) mf ∧
                                                  let sslE := { sslf with
                                                    err_code := 0#32 - rc, read_shutdown := 2#8,
                                                    write_shutdown := 2#8 }
                                                  ∀ mEnd, (Eq (sslE.At sslPtr) ⋆ Rf) mEnd →
                                                    Q (-1#32, ()) mEnd) ?_ ?_
                                              · rintro _ ⟨⟩ mf ⟨sslf, Rf, hmf, hQf⟩
                                                sym => fsteps; ftactic =>
                                                  rename_i mEnd hmEnd
                                                  let sslE := { sslf with
                                                    err_code := 0#32 - rc, read_shutdown := 2#8,
                                                    write_shutdown := 2#8 }
                                                  obtain ⟨mA, huA, mB, huB, hR⟩ := unwind_two_ri (by
                                                    dsimp only [sslE, BSSL_SSL.At]
                                                    framecalc using hmEnd :
                                                      (region outLenPtr 8 ⋆ region rlenPtr 8 ⋆
                                                        (Eq (sslE.At sslPtr) ⋆ Rf)) mEnd)
                                                  exact ⟨mA, huA, mB, huB, hQf mB hR⟩
                                              · intro Jf hJf
                                                by_cases hflB : outLen ≠ 0#64 ∧
                                                    outLen.ule ssl7.write_buf_cap = true
                                                · rw [ite_eq_left hflB] at h7
                                                  rcases hflB with ⟨hoNe, hoLe⟩
                                                  have := bv64_ne_zero_toNat_pos_ri hoNe
                                                  have : outLen.toNat ≤ ssl7.write_buf_cap.toNat :=
                                                    by simpa [BitVec.ule] using hoLe
                                                  sym => fsteps_nogrp; ftactic =>
                                                    refine wpRoInd_call_m hMemcpy
                                                      (bsslMemcpyU8Spec_mono_ri ro _ _ _ _ _ _ ?_
                                                        (fun _ _ _ _ hf => False.elim hf) h7)
                                                    rintro ⟨⟩ m8 ⟨ssl8, R8, hm8, hmz8⟩
                                                    rw [← haddrO] at hm8
                                                    sym => fsteps_nogrp; ftactic =>
                                                      refine wpRoInd_call_m hMemzero
                                                        (bsslMemzeroU8Spec_mono_ri _ _ _ _ _ _ ?_
                                                          (fun _ _ _ _ hf => False.elim hf) hmz8)
                                                      rintro ⟨⟩ m9 ⟨ssl9, R9, hm9, h9⟩
                                                      rw [← haddrO] at hm9
                                                      sym => fsteps_nogrp; ftactic =>
                                                        rename_i m10 hm10
                                                        let sslW := { ssl9 with
                                                          write_buf_off := 0#64,
                                                          write_buf_len := outLen }
                                                        have hm10' : (cell64 outLenPtr outLen ⋆
                                                            Eq (sslW.At sslPtr) ⋆ R9) m10 := by
                                                          rw [haddrO] at hm10
                                                          dsimp only [sslW, BSSL_SSL.At]
                                                          framecalc using hm10
                                                        refine wpRoInd_call_m hFlush
                                                          (hFlushMono _ _ _ _ _ _ ?_
                                                            (fun _ _ _ _ hf => False.elim hf)
                                                            (h9 m10 hm10'))
                                                        rintro ⟨_, ⟨⟩⟩ mf hmf
                                                        sym => fsteps_nogrp; ftactic => exact hmf
                                                · rw [ite_eq_right hflB] at h7
                                                  by_cases ho0 : outLen = 0#64
                                                  · subst ho0; sym => fsteps_nogrp; ftactic =>
                                                      exact h7
                                                  · have := bv64_ne_zero_toNat_pos_ri ho0
                                                    have := bv64_gt_of_not_ule_ri fun x =>
                                                      hflB ⟨ho0, x⟩
                                                    sym => fsteps_nogrp; ftactic => exact h7
                                        · rw [ite_eq_right hrcN] at h7
                                          by_cases hrc2 : rc = 2#32
                                          · subst hrc2; rw [ite_eq_left rfl] at h7
                                            rcases h7 with ⟨outLen, ssl7, R7, hm7, h7⟩
                                            rw [← haddrO] at hm7
                                            by_cases ho0 : outLen = 0#64
                                            · subst ho0; rw [ite_eq_left rfl] at h7
                                              sym => fsteps_nogrp; ftactic =>
                                                obtain ⟨mA, huA, mB, huB, hR⟩ := unwind_c64_r8_ri
                                                  (by rw [haddrO] at hm7; fperm hm7 :
                                                    (cell64 outLenPtr 0#64 ⋆ region rlenPtr 8 ⋆
                                                      (Eq (ssl7.At sslPtr) ⋆ R7)) m7)
                                                refine ⟨mA, huA, ?_⟩
                                                sym => fsteps_nogrp; ftactic =>
                                                  refine ⟨mB, huB, ?_⟩
                                                  sym => fsteps_nogrp; ftactic =>
                                                    exact ih k' () mB (Nat.lt_succ_self _)
                                                      (h7 mB hR)
                                            · rw [ite_eq_right ho0] at h7
                                              have := bv64_ne_zero_toNat_pos_ri ho0
                                              by_cases hovf : ssl7.write_buf_cap.ult outLen = true
                                              · rw [ite_eq_left hovf] at h7
                                                have : ssl7.write_buf_cap.toNat < outLen.toNat :=
                                                  by simpa [BitVec.ult] using hovf
                                                sym => fsteps_nogrp; ftactic =>
                                                  refine wpRoInd_call_m hMemzero
                                                    (bsslMemzeroU8Spec_mono_ri _ _ _ _ _ _ ?_
                                                      (fun _ _ _ _ hf => False.elim hf) h7)
                                                  rintro ⟨⟩ m8 ⟨ssl8, R8, hm8, hQ8⟩
                                                  sym => fsteps; ftactic =>
                                                    rename_i m9 hm9
                                                    let sslE := { ssl8 with err_code := 80#32 }
                                                    obtain ⟨mA, huA, mB, huB, hR⟩ := unwind_two_ri
                                                      (by dsimp only [sslE, BSSL_SSL.At]
                                                          framecalc using hm9 :
                                                            (region outLenPtr 8 ⋆ region rlenPtr 8 ⋆
                                                              (Eq (sslE.At sslPtr) ⋆ R8)) m9)
                                                    exact ⟨mA, huA, mB, huB, hQ8 mB hR⟩
                                              · rw [ite_eq_right hovf] at h7
                                                have := bv64_le_of_not_ult_ri hovf
                                                sym => fsteps_nogrp; ftactic =>
                                                  refine wpRoInd_call_m hMemcpy
                                                    (bsslMemcpyU8Spec_mono_ri ro _ _ _ _ _ _ ?_
                                                      (fun _ _ _ _ hf => False.elim hf) h7)
                                                  rintro ⟨⟩ m8 ⟨ssl8, R8, hm8, hmz8⟩
                                                  rw [← haddrO] at hm8
                                                  sym => fsteps_nogrp; ftactic =>
                                                    refine wpRoInd_call_m hMemzero
                                                      (bsslMemzeroU8Spec_mono_ri _ _ _ _ _ _ ?_
                                                        (fun _ _ _ _ hf => False.elim hf) hmz8)
                                                    rintro ⟨⟩ m9 ⟨ssl9, R9, hm9, h9⟩
                                                    rw [← haddrO] at hm9
                                                    sym => fsteps_nogrp; ftactic =>
                                                      rename_i m10 hm10
                                                      let sslW := { ssl9 with
                                                        write_buf_off := 0#64,
                                                        write_buf_len := outLen }
                                                      have hm10' : (cell64 outLenPtr outLen ⋆
                                                          Eq (sslW.At sslPtr) ⋆ R9) m10 := by
                                                        rw [haddrO] at hm10
                                                        dsimp only [sslW, BSSL_SSL.At]
                                                        framecalc using hm10
                                                      refine wpRoInd_call_m hFlush
                                                        (hFlushMono _ _ _ _ _ _ ?_
                                                          (fun _ _ _ _ hf => False.elim hf)
                                                          (h9 m10 hm10'))
                                                      rintro ⟨fl2, ⟨⟩⟩ m11 ⟨R11, hm11, hQ11⟩
                                                      obtain ⟨mA, huA, mB, huB, hR⟩ :=
                                                        unwind_two_ri hm11
                                                      have h11 := hQ11 mB hR
                                                      by_cases hfl2 : fl2.sle 0#32 = true
                                                      · rw [ite_eq_left hfl2] at h11
                                                        sym => fsteps; ftactic =>
                                                          exact ⟨mA, huA, mB, huB, h11⟩
                                                      · rw [ite_eq_right hfl2] at h11
                                                        sym => fsteps_nogrp; ftactic =>
                                                          refine ⟨mA, huA, ?_⟩
                                                          sym => fsteps_nogrp; ftactic =>
                                                            refine ⟨mB, huB, ?_⟩
                                                            sym => fsteps_nogrp; ftactic =>
                                                              exact ih k' () mB
                                                                (Nat.lt_succ_self _) h11
                                          · rw [ite_eq_right hrc2] at h7
                                            rcases h7 with ⟨outLen, ssl7, R7, hm7, h7⟩
                                            rw [← haddrO] at hm7
                                            by_cases ho0 : outLen = 0#64
                                            · subst ho0; rw [ite_eq_right (by simp)] at h7
                                              sym => fsteps_nogrp; ftactic =>
                                                obtain ⟨mA, huA, mB, huB, hR⟩ := unwind_c64_r8_ri
                                                  (by rw [haddrO] at hm7; fperm hm7 :
                                                    (cell64 outLenPtr 0#64 ⋆ region rlenPtr 8 ⋆
                                                      (Eq (ssl7.At sslPtr) ⋆ R7)) m7)
                                                refine ⟨mA, huA, ?_⟩
                                                sym => fsteps_nogrp; ftactic =>
                                                  refine ⟨mB, huB, ?_⟩
                                                  sym => fsteps_nogrp; ftactic =>
                                                    exact ih k' () mB (Nat.lt_succ_self _)
                                                      (h7 mB hR)
                                            · rw [ite_eq_left ho0] at h7
                                              have := bv64_ne_zero_toNat_pos_ri ho0
                                              sym => fsteps_nogrp; ftactic =>
                                                rename_i m8 hm8
                                                let sslN := { ssl7 with
                                                  app_buf_off := 0#64, app_buf_len := outLen }
                                                obtain ⟨mA, huA, mB, huB, hR⟩ := unwind_c64_r8_ri
                                                  (by rw [haddrO] at hm8
                                                      dsimp only [sslN, BSSL_SSL.At]
                                                      framecalc using hm8 :
                                                        (cell64 outLenPtr outLen ⋆ region rlenPtr 8
                                                          ⋆ (Eq (sslN.At sslPtr) ⋆ R7)) m8)
                                                refine ⟨mA, huA, ?_⟩
                                                sym => fsteps_nogrp; ftactic =>
                                                  refine ⟨mB, huB, ?_⟩
                                                  sym => fsteps_nogrp; ftactic =>
                                                    exact ih k' () mB (Nat.lt_succ_self _)
                                                      (h7 mB hR)
                  · intro Jhs hJhs
                    refine wpRoInd_call_m hInInit ?_
                    dsimp only [bsslSslInInitSpec, vals, Arg.val]; rw [ite_eq_right hs0]
                    refine ⟨ssl1, R1, hm1, ?_⟩
                    by_cases hii : sslInInitVal ssl1 ≠ 0#32
                    · rw [ite_eq_left hii] at hrest1
                      sym => fsteps; ftactic =>
                        refine wpRoInd_call_m hDoHs
                          (hDoHsMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) hrest1)
                        rintro ⟨hrc, ⟨⟩⟩ m2 h2; dsimp only at h2
                        by_cases hhrc : hrc.sle 0#32 = true
                        · rw [ite_eq_left hhrc] at h2; sym => fsteps
                        · rw [ite_eq_right hhrc] at h2
                          sym => fsteps_nogrp; ftactic => exact h2
                    · rw [ite_eq_right hii] at hrest1
                      have hii0 : sslInInitVal ssl1 = 0#32 := Classical.byContradiction hii
                      rw [hii0]; sym => fsteps_nogrp; ftactic => exact hrest1
      · intro JL hJL; sym => fsteps_nogrp; ftactic => exact hJL n0 () m0 hinv0

#assert_std3 ssl_read_impl_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
