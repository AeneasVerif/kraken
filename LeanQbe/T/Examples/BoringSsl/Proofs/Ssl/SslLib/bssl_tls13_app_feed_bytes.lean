/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib.bssl_tls13_app_feed_bytes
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
# FrameCalc V2.9 WP Proof of `bssl_tls13_app_feed_bytes`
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
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx
open scoped LeanQbe.T.FC

private theorem unwind_slot8_af {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 8 ⋆ R) m) : ∃ mRest, (Eq mRest ⋆ region p 8) m ∧ R mRest := by
  have hc : (R ⋆ region p 8) m := by fperm h
  obtain ⟨mRest, mSlot, hu, hd, hR, hS⟩ := sep_iff.mp hc
  exact ⟨mRest, sep_iff.mpr ⟨mRest, mSlot, hu, hd, rfl, hS⟩, hR⟩

private theorem cell64_to_reg8_af {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v ⋆ R) m) : (region p 8 ⋆ R) m :=
  sep_mono (fun _ hx => ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 _, hx.symm⟩) h

private theorem zext64_u16_ofNat_af {n : Nat} (hn : n < 2 ^ 16) :
    BitVec.setWidth 64 (BitVec.ofNat 16 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem bsslMemcpyU8Spec_mono_af (ro : RoState) : (bsslMemcpyU8Spec ro).Mono := by
  intro a m Q1 Q2 X1 X2 hQ _ h
  rcases h with ⟨h0, hq⟩ | ⟨hself, hreg, hq⟩ | ⟨bs, R, hlen, hm, hsrc, hcont⟩
  · exact Or.inl ⟨h0, hQ _ _ hq⟩
  · exact Or.inr (Or.inl ⟨hself, hreg, hQ _ _ hq⟩)
  · exact Or.inr (Or.inr ⟨bs, R, hlen, hm, hsrc, fun m' hm' => hQ _ _ (hcont m' hm')⟩)

-- preflight: allow-maxhb: streaming post-handshake record compaction and KeyUpdate WP proof
set_option maxHeartbeats 1000000 in
/-- Core loop helper for `bssl_tls13_app_feed_bytes` once `hs` is valid and `dataLen` fits in
`read_buf`. -/
private theorem app_feed_main_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {failEmitSpec : Spec [i64, i32, i64, i64, i64, i8] [i32]}
    {appRecvSpec : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    {consumeSpec : Spec [i64, i64] []}
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit_cap" failEmitSpec)
    (hFailEmitMono : failEmitSpec.Mono)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hU16 : Γ.Has "sl_u16" (slU16Spec ro))
    (hAppRecv : Γ.Has "bssl_tls13_app_recv_record_cap" appRecvSpec)
    (hAppRecvMono : appRecvSpec.Mono)
    (hConsume : Γ.Has "sl_consume_read_buf" consumeSpec)
    (hConsumeMono : consumeSpec.Mono)
    (hsPtr dataPtr dataLen outBufPtr outLenPtr outCap : BitVec 64)
    (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (houtNe : outLenPtr ≠ 0#64) (oldOut : BitVec 64) (R0 : Mem 64 → Prop)
    (hm0 : (cell64 outLenPtr oldOut ⋆ R0) m) (hhsNe : hsPtr ≠ 0#64)
    (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop)
    (hmHs : (Eq (hs.At hsPtr) ⋆ R) (Mem.storeInt m outLenPtr 8 (0#64).toInt))
    (hdead0 : hs.dead = 0#8) (hst14 : hs.state = 14#32) (hrbNe : hs.read_buf ≠ 0#64)
    (hcap5 : 5 ≤ hs.read_buf_cap.toNat) (hdataOk : ¬(dataLen ≠ 0#64 ∧ dataPtr = 0#64))
    (hfitLen : dataLen.toNat ≤ (hs.read_buf_cap - hs.read_buf_len).toNat)
    (hrest1 :
      let m0 := Mem.storeInt m outLenPtr 8 (0#64).toInt
      if dataLen ≠ 0#64 then
        bsslMemcpyU8Spec ro (hs.read_buf + hs.read_buf_len, dataPtr, dataLen, ()) m0
          (fun () m1 =>
            ∃ (hs1 : SSL_HANDSHAKE) (R1 : Mem 64 → Prop),
              (Eq (hs1.At hsPtr) ⋆ R1) m1 ∧
              let hs2 := { hs1 with read_buf_len := hs1.read_buf_len + dataLen }
              ∀ m2, (Eq (hs2.At hsPtr) ⋆ R1) m2 →
                ∃ n, appFeedLoopInv ro failEmitSpec appRecvSpec consumeSpec
                  hsPtr outBufPtr outLenPtr outCap Q n m2)
          (fun _ _ _ _ => False)
      else
        ∃ n, appFeedLoopInv ro failEmitSpec appRecvSpec consumeSpec
          hsPtr outBufPtr outLenPtr outCap Q n m0) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_app_feed_bytes_body
      (hsPtr, dataPtr, dataLen, outBufPtr, outLenPtr, outCap, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_app_feed_bytes_body]
  have hdead32 : BitVec.setWidth 32 hs.dead = 0#32 := by rw [hdead0]; decide
  sym =>
    fsteps_nogrp; ftactic =>
      rename_i m0 hm0' _
      have hmHs0 : (Eq (hs.At hsPtr) ⋆ R) m0 := hmHs
      clear hm0 hm0' hmHs
      sym =>
        fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
        fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
        ftactic =>
          have hMain : J () m0 := by
            apply hJ () m0
            sym =>
              fstep; fstep; fstep; fstep; fstep; fstep; fstep
              ftactic =>
              refine FC.Head.wpRoInd_join_group (ts := [])
                (fun () m2 =>
                  ∃ n0, appFeedLoopInv ro failEmitSpec appRecvSpec consumeSpec
                    hsPtr outBufPtr outLenPtr outCap Q n0 m2) ?_ ?_
              · rintro _ ⟨⟩ m2 ⟨n0, hinv0⟩
                refine FC.Head.wpRoInd_join_group (ts := [])
                  (fun () me =>
                    ∃ (curOut : BitVec 64) (Ro : Mem 64 → Prop),
                      (cell64 outLenPtr curOut ⋆ Ro) me ∧
                      ∀ m', (cell64 outLenPtr 0#64 ⋆ Ro) m' → Q (1#32, ()) m') ?_ ?_
                · rintro _ ⟨⟩ me ⟨curOut, Ro, hme, hQe⟩
                  sym => fsteps; ftactic => framecalc
                · intro Jbr hJbr
                  refine aead_wpRoInd_loop1 (ts := [])
                    (fun k _ ml =>
                      appFeedLoopInv ro failEmitSpec appRecvSpec consumeSpec
                        hsPtr outBufPtr outLenPtr outCap Q k ml) ?_ ?_
                  · rintro JL k ⟨⟩ ml ih hinvK
                    cases k with
                    | zero =>
                      rcases hinvK with ⟨hsL, RL, hlt5, hml, hFin⟩
                      have hlt5N : hsL.read_buf_len.toNat < 5 := by simpa [BitVec.ult] using hlt5
                      sym => fsteps_nogrp; ftactic => exact hFin
                    | succ k' =>
                      rcases hinvK with ⟨hsL, RL, hml, hstep⟩
                      by_cases hlt5 : hsL.read_buf_len.ult 5#64 = true
                      · rw [ite_eq_left hlt5] at hstep
                        have hlt5N : hsL.read_buf_len.toNat < 5 := by simpa [BitVec.ult] using hlt5
                        sym => fsteps_nogrp; ftactic => exact hstep
                      · rw [ite_eq_right hlt5] at hstep
                        rcases hstep with ⟨b0, b1, hRd, hrestL⟩
                        have hge5 : 5 ≤ hsL.read_buf_len.toNat := by
                          simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hlt5
                          omega
                        let rbodyN := b0.toNat * 256 + b1.toNat
                        have hlt16 : rbodyN < 2 ^ 16 := by
                          have := UInt8.toNat_lt b0; have := UInt8.toNat_lt b1; omega
                        have hz : BitVec.setWidth 64 (BitVec.ofNat 16 rbodyN) =
                            BitVec.ofNat 64 rbodyN := zext64_u16_ofNat_af hlt16
                        sym =>
                          fsteps_nogrp; ftactic =>
                            refine wpRoInd_call_m hU16 ⟨b0, b1, hRd, ?_⟩
                            by_cases hovfR : 16704 < rbodyN
                            · rw [ite_eq_left hovfR] at hrestL
                              have hovfN : 16704 < (BitVec.setWidth 64
                                  (BitVec.ofNat 16 rbodyN)).toNat := by
                                rw [hz, BitVec.toNat_ofNat,
                                  Nat.mod_eq_of_lt (by omega : rbodyN < 2 ^ 64)]; exact hovfR
                              sym => fsteps; ftactic =>
                                exact FC.Head.head_wpRoInd_call_ret rfl rfl
                                  (hFailEmit _ ml Q X (hFailEmitMono _ _ _ _ _ _ (fun _ _ h => h)
                                    (fun _ _ _ _ hf => False.elim hf) hrestL))
                            · rw [ite_eq_right hovfR] at hrestL
                              let rlen : BitVec 64 := 5#64 + BitVec.ofNat 64 rbodyN
                              have hnotOvfN : (BitVec.setWidth 64
                                  (BitVec.ofNat 16 rbodyN)).toNat ≤ 16704 := by
                                rw [hz, BitVec.toNat_ofNat,
                                  Nat.mod_eq_of_lt (by omega : rbodyN < 2 ^ 64)]; omega
                              by_cases hshort : hsL.read_buf_len.ult rlen = true
                              · rw [ite_eq_left hshort] at hrestL
                                have hshortN : hsL.read_buf_len.toNat <
                                    (5#64 + BitVec.setWidth 64 (BitVec.ofNat 16 rbodyN)).toNat := by
                                  rw [hz]; dsimp only [rlen] at hshort
                                  simpa [BitVec.ult] using hshort
                                sym => fsteps_nogrp; ftactic => exact hrestL
                              · rw [ite_eq_right hshort] at hrestL
                                have hfitRlen : (5#64 + BitVec.setWidth 64
                                    (BitVec.ofNat 16 rbodyN)).toNat ≤ hsL.read_buf_len.toNat := by
                                  rw [hz]; dsimp only [rlen] at hshort
                                  simp only [BitVec.ult, decide_eq_true_eq] at hshort; omega
                                sym =>
                                  fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
                                  ftactic =>
                                    refine FC.Head.head_wpRoInd_stackalloc hml
                                      ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                                    intro stepPtr segS _ hSL _ mS hmS done hdone
                                    have haddr0 :
                                        stepPtr + BitVec.signExtend 64 (0 : BitVec 32) *
                                          (8 : BitVec 64) = stepPtr := by simp
                                    sym =>
                                      fsteps_nogrp; ftactic =>
                                        rename_i mS1 hmS1
                                        have hmS1' : (cell64 stepPtr 0#64 ⋆
                                            Eq (hsL.At hsPtr) ⋆ RL) mS1 := by
                                          dsimp only [SSL_HANDSHAKE.At]; framecalc using hmS1
                                        refine wpRoInd_call_m hAppRecv
                                          (hAppRecvMono _ _ _ _ _ _ ?_
                                            (fun _ _ _ _ hf => False.elim hf)
                                            (by dsimp only [vals, Arg.val]; rw [haddr0, hz]
                                                exact hrestL stepPtr mS1 hmS1'))
                                        rintro ⟨rc, ⟨⟩⟩ m2 hCons
                                        refine wpRoInd_call_m hConsume
                                          (hConsumeMono _ _ _ _ _ _ ?_
                                            (fun _ _ _ _ hf => False.elim hf)
                                            (by dsimp only [vals, Arg.val]; rw [hz]; exact hCons))
                                        rintro ⟨⟩ m3 ⟨stepLen, R3, hm3, hrest3⟩
                                        have hm3' : (cell64
                                            (stepPtr + BitVec.signExtend 64 (0 : BitVec 32) *
                                              (8 : BitVec 64)) stepLen ⋆ R3) m3 := by
                                          rw [haddr0]; exact hm3
                                        clear hm3
                                        by_cases hneg : rc.slt 0#32 = true
                                        · rw [ite_eq_left hneg] at hrest3
                                          rcases hrest3 with ⟨curOut, R4, hm3b, hQ4⟩
                                          clear hm3'
                                          have hm3b' : (cell64
                                              (stepPtr + BitVec.signExtend 64 (0 : BitVec 32) *
                                                (8 : BitVec 64)) stepLen ⋆
                                              cell64 outLenPtr curOut ⋆ R4) m3 := by
                                            rw [haddr0]; exact hm3b
                                          clear hm3b
                                          sym => fsteps; ftactic =>
                                            rename_i m4 hm4
                                            obtain ⟨mRest, hUnw, hR⟩ := unwind_slot8_af
                                              (cell64_to_reg8_af (by
                                                rw [haddr0] at hm4
                                                fperm hm4 : (cell64 stepPtr stepLen ⋆
                                                  (cell64 outLenPtr stepLen ⋆ R4)) m4))
                                            exact ⟨mRest, hUnw, hQ4 mRest hR⟩
                                        · rw [ite_eq_right hneg] at hrest3
                                          by_cases hrc0 : rc = 0#32
                                          · subst hrc0; rw [ite_eq_left rfl] at hrest3
                                            rcases hrest3 with ⟨curOut, R4, hm3b, hQ4⟩
                                            clear hm3'
                                            sym => fsteps; ftactic =>
                                              rename_i m4 hm4
                                              obtain ⟨mRest, hUnw, hR⟩ := unwind_slot8_af
                                                (cell64_to_reg8_af (by
                                                  fperm hm4 : (cell64 stepPtr stepLen ⋆
                                                    (cell64 outLenPtr 0#64 ⋆ R4)) m4))
                                              exact ⟨mRest, hUnw, hQ4 mRest hR⟩
                                          · rw [ite_eq_right hrc0] at hrest3
                                            by_cases hrc2 : rc = 2#32
                                            · subst hrc2; rw [ite_eq_left rfl] at hrest3
                                              by_cases hsl0 : stepLen = 0#64
                                              · subst hsl0
                                                rw [ite_eq_right (by simp)] at hrest3
                                                sym => fsteps_nogrp; ftactic =>
                                                  obtain ⟨mRest, hUnw, hR⟩ := unwind_slot8_af
                                                    (cell64_to_reg8_af (by
                                                      rw [haddr0] at hm3'; exact hm3'))
                                                  refine ⟨mRest, hUnw, ?_⟩
                                                  sym => fsteps_nogrp; ftactic =>
                                                    exact ih k' () mRest (Nat.lt_succ_self _)
                                                      (hrest3 mRest hR)
                                              · rw [ite_eq_left hsl0] at hrest3
                                                rcases hrest3 with ⟨curOut, R4, hm3b, hQ4⟩
                                                clear hm3'
                                                have hslPos : 0 < stepLen.toNat :=
                                                  Classical.byContradiction fun h =>
                                                    hsl0 (BitVec.eq_of_toNat_eq (by simp; omega))
                                                have hm3b' : (cell64
                                                    (stepPtr + BitVec.signExtend 64
                                                      (0 : BitVec 32) * (8 : BitVec 64)) stepLen ⋆
                                                    cell64 outLenPtr curOut ⋆ R4) m3 := by
                                                  rw [haddr0]; exact hm3b
                                                clear hm3b
                                                sym => fsteps; ftactic =>
                                                  rename_i m4 hm4
                                                  obtain ⟨mRest, hUnw, hR⟩ := unwind_slot8_af
                                                    (cell64_to_reg8_af (by
                                                      rw [haddr0] at hm4
                                                      fperm hm4 : (cell64 stepPtr stepLen ⋆
                                                        (cell64 outLenPtr stepLen ⋆ R4)) m4))
                                                  exact ⟨mRest, hUnw, hQ4 mRest hR⟩
                                            · rw [ite_eq_right hrc2] at hrest3
                                              by_cases hsl0 : stepLen = 0#64
                                              · subst hsl0
                                                rw [ite_eq_right (by simp)] at hrest3
                                                sym => fsteps_nogrp; ftactic =>
                                                  obtain ⟨mRest, hUnw, hR⟩ := unwind_slot8_af
                                                    (cell64_to_reg8_af (by
                                                      rw [haddr0] at hm3'; exact hm3'))
                                                  refine ⟨mRest, hUnw, ?_⟩
                                                  sym => fsteps_nogrp; ftactic =>
                                                    exact ih k' () mRest (Nat.lt_succ_self _)
                                                      (hrest3 mRest hR)
                                              · rw [ite_eq_left hsl0] at hrest3
                                                rcases hrest3 with ⟨curOut, R4, hm3b, hQ4⟩
                                                clear hm3'
                                                have hslPos : 0 < stepLen.toNat :=
                                                  Classical.byContradiction fun h =>
                                                    hsl0 (BitVec.eq_of_toNat_eq (by simp; omega))
                                                have hm3b' : (cell64
                                                    (stepPtr + BitVec.signExtend 64
                                                      (0 : BitVec 32) * (8 : BitVec 64)) stepLen ⋆
                                                    cell64 outLenPtr curOut ⋆ R4) m3 := by
                                                  rw [haddr0]; exact hm3b
                                                clear hm3b
                                                sym => fsteps; ftactic =>
                                                  rename_i m4 hm4
                                                  obtain ⟨mRest, hUnw, hR⟩ := unwind_slot8_af
                                                    (cell64_to_reg8_af (by
                                                      rw [haddr0] at hm4
                                                      fperm hm4 : (cell64 stepPtr stepLen ⋆
                                                        (cell64 outLenPtr stepLen ⋆ R4)) m4))
                                                  exact ⟨mRest, hUnw, hQ4 mRest hR⟩
                  · intro JL hJL
                    sym => fsteps_nogrp; ftactic => exact hJL n0 () m2 hinv0
              · intro Japp hJapp
                by_cases hdl0 : dataLen = 0#64
                · subst hdl0; simp only [not_true_eq_false, ↓reduceIte] at hrest1
                  sym => fsteps; ftactic => exact hrest1
                · rw [ite_eq_left hdl0] at hrest1
                  have hdlPos : 0 < dataLen.toNat :=
                    Classical.byContradiction fun h =>
                      hdl0 (BitVec.eq_of_toNat_eq (by simp; omega))
                  sym =>
                    fsteps_nogrp; ftactic =>
                      refine wpRoInd_call_m hMemcpy
                        (bsslMemcpyU8Spec_mono_af ro _ _ _ _ _ _ ?_
                          (fun _ _ _ _ hf => False.elim hf) hrest1)
                      rintro ⟨⟩ m1 ⟨hs1, R1, hm1, hpost1⟩
                      sym =>
                        fsteps_nogrp; ftactic =>
                          rename_i m2 hm2
                          let hs2 := { hs1 with read_buf_len := hs1.read_buf_len + dataLen }
                          have hm2' : (Eq (hs2.At hsPtr) ⋆ R1) m2 := by
                            dsimp only [hs2, SSL_HANDSHAKE.At]; framecalc using hm2
                          exact hpost1 m2 hm2'
          by_cases hdl0 : dataLen = 0#64
          · subst hdl0
            sym => fstep; fstep; ftactic =>
              exact FC.Head.head_wpRoInd_jump rfl rfl hMain
          · have hdNe : dataPtr ≠ 0#64 := fun h => hdataOk ⟨hdl0, h⟩
            have hdlPos : 0 < dataLen.toNat :=
              Classical.byContradiction fun h => hdl0 (BitVec.eq_of_toNat_eq (by simp; omega))
            sym => fstep; fstep; fstep; fstep; ftactic =>
              exact FC.Head.head_wpRoInd_jump rfl rfl hMain

set_option maxHeartbeats 600000 in
/-- WP soundness proof for `bssl_tls13_app_feed_bytes` against `bsslTls13AppFeedBytesSpec`. -/
public theorem bssl_tls13_app_feed_bytes_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {failEmitSpec : Spec [i64, i32, i64, i64, i64, i8] [i32]}
    {appRecvSpec : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    {consumeSpec : Spec [i64, i64] []}
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit_cap" failEmitSpec)
    (hFailEmitMono : failEmitSpec.Mono)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hU16 : Γ.Has "sl_u16" (slU16Spec ro))
    (hAppRecv : Γ.Has "bssl_tls13_app_recv_record_cap" appRecvSpec)
    (hAppRecvMono : appRecvSpec.Mono)
    (hConsume : Γ.Has "sl_consume_read_buf" consumeSpec)
    (hConsumeMono : consumeSpec.Mono) :
    ∀ xs m Q X, bsslTls13AppFeedBytesSpec ro failEmitSpec appRecvSpec consumeSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_app_feed_bytes_body xs m Q X := by
  rintro ⟨hsPtr, dataPtr, dataLen, outBufPtr, outLenPtr, outCap, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_tls13_app_feed_bytes_body, bsslTls13AppFeedBytesSpec] at hpre ⊢
  by_cases hout0 : outLenPtr = 0#64
  · subst hout0; rw [ite_eq_left rfl] at hpre
    by_cases hhs0 : hsPtr = 0#64
    · subst hhs0; sym => fsteps
    · sym => fsteps
  · rw [ite_eq_right hout0] at hpre
    rcases hpre with ⟨oldOut, R0, hm0, hrest0⟩
    by_cases hhs0 : hsPtr = 0#64
    · subst hhs0
      sym =>
        fsteps_nogrp; ftactic =>
          rename_i m0 hm0'
          have hq := hrest0 m0 (by fperm hm0'); rw [ite_eq_left rfl] at hq
          sym => fsteps
    · have hStore : (cell64 outLenPtr 0#64 ⋆ R0)
          (Mem.storeInt m outLenPtr 8 (0#64).toInt) := by
        have h1 : (Eq ((Int.toBytes 8 oldOut.toInt).At outLenPtr) ⋆ R0) m := hm0
        exact Mem.storeInt_sep outLenPtr 8 (Int.toBytes 8 oldOut.toInt) R0 m
          ⟨h1, Int.toBytes_length 8 _⟩ (0#64).toInt
      have h1 := hrest0 (Mem.storeInt m outLenPtr 8 (0#64).toInt) hStore
      rw [ite_eq_right hhs0] at h1
      rcases h1 with ⟨hs, R, hmHs, hrest1⟩
      by_cases hbad : hs.dead ≠ 0#8 ∨ hs.state ≠ 14#32 ∨ hs.read_buf = 0#64 ∨
          hs.read_buf_cap.ult 5#64 = true ∨ (dataLen ≠ 0#64 ∧ dataPtr = 0#64)
      · rw [ite_eq_left hbad] at hrest1
        sym =>
          fsteps_nogrp; ftactic =>
            rename_i m0 hm0' _
            have hmHs0 : (Eq (hs.At hsPtr) ⋆ R) m0 := hmHs
            have hQ0 : Q (-80#32, ()) m0 := hrest1
            clear hm0 hm0' hmHs hrest1
            by_cases hd : hs.dead = 0#8
            · have hd32 : BitVec.setWidth 32 hs.dead = 0#32 := by rw [hd]; decide
              by_cases hst : hs.state ≠ 14#32
              · sym => fsteps
              · by_cases hrb : hs.read_buf = 0#64
                · sym => fsteps
                · by_cases hcap : hs.read_buf_cap.ult 5#64 = true
                  · have h5 : hs.read_buf_cap.toNat < 5 := by simpa [BitVec.ult] using hcap
                    sym => fsteps
                  · have h5 : 5 ≤ hs.read_buf_cap.toNat := by
                      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at hcap; omega
                    have ⟨hdl, hdp⟩ : dataLen ≠ 0#64 ∧ dataPtr = 0#64 := by
                      rcases hbad with h | h | h | h | h
                      · exact absurd hd h
                      · exact absurd h hst
                      · exact absurd h hrb
                      · exact absurd h hcap
                      · exact h
                    have hdlPos : 0 < dataLen.toNat :=
                      Classical.byContradiction fun h =>
                        hdl (BitVec.eq_of_toNat_eq (by simp; omega))
                    subst hdp; sym => fsteps
            · have hd32 : BitVec.setWidth 32 hs.dead ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hd
              sym => fsteps
      · rw [ite_eq_right hbad] at hrest1
        have hdead0 : hs.dead = 0#8 := Classical.byContradiction fun h => hbad (Or.inl h)
        have hdead32 : BitVec.setWidth 32 hs.dead = 0#32 := by rw [hdead0]; decide
        have hst14 : hs.state = 14#32 :=
          Classical.byContradiction fun h => hbad (Or.inr (Or.inl h))
        have hrbNe : hs.read_buf ≠ 0#64 := fun h => hbad (Or.inr (Or.inr (Or.inl h)))
        have hcap5 : 5 ≤ hs.read_buf_cap.toNat := by
          have h : ¬hs.read_buf_cap.ult 5#64 = true :=
            fun x => hbad (Or.inr (Or.inr (Or.inr (Or.inl x))))
          simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h; omega
        have hdataOk : ¬(dataLen ≠ 0#64 ∧ dataPtr = 0#64) :=
          fun x => hbad (Or.inr (Or.inr (Or.inr (Or.inr x))))
        by_cases hovf : (hs.read_buf_cap - hs.read_buf_len).ult dataLen = true
        · rw [ite_eq_left hovf] at hrest1
          have hovfN : (hs.read_buf_cap - hs.read_buf_len).toNat < dataLen.toNat := by
            simpa [BitVec.ult] using hovf
          have hdlNe : dataLen ≠ 0#64 := fun h => by subst h; simp at hovfN
          have hdNe : dataPtr ≠ 0#64 := fun h => hdataOk ⟨hdlNe, h⟩
          have hdlPos : 0 < dataLen.toNat :=
            Classical.byContradiction fun h => hdlNe (BitVec.eq_of_toNat_eq (by simp; omega))
          sym =>
            fsteps_nogrp; ftactic =>
              rename_i m0 hm0' _
              have hmHs0 : (Eq (hs.At hsPtr) ⋆ R) m0 := hmHs
              clear hm0 hm0' hmHs
              have hf0 : failEmitSpec (hsPtr, 22#32, outBufPtr, outLenPtr, outCap, 0#8, ()) m0
                  Q (fun _ _ _ _ => False) := hrest1
              sym => fsteps; ftactic =>
                exact FC.Head.head_wpRoInd_call_ret rfl rfl
                  (hFailEmit _ m0 Q X (hFailEmitMono _ _ _ _ _ _ (fun _ _ h => h)
                    (fun _ _ _ _ hf => False.elim hf) hf0))
        · rw [ite_eq_right hovf] at hrest1
          have hfitLen : dataLen.toNat ≤ (hs.read_buf_cap - hs.read_buf_len).toNat := by
            simp only [BitVec.ult, decide_eq_true_eq] at hovf; omega
          exact app_feed_main_wp ro Γ Ψ hFailEmit hFailEmitMono hMemcpy hU16 hAppRecv hAppRecvMono
            hConsume hConsumeMono hsPtr dataPtr dataLen outBufPtr outLenPtr outCap m Q X
            hout0 oldOut R0 hm0 hhs0 hs R hmHs hdead0 hst14 hrbNe hcap5 hdataOk hfitLen hrest1

#assert_std3 bssl_tls13_app_feed_bytes_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
