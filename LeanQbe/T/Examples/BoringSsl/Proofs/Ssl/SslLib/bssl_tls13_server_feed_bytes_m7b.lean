/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib.bssl_tls13_server_feed_bytes_m7b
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
# FrameCalc V2.9 WP Proof of `bssl_tls13_server_feed_bytes_m7b`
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

private theorem unwind_slot8_sf {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region p 8 ⋆ R) m) : ∃ mRest, (Eq mRest ⋆ region p 8) m ∧ R mRest := by
  have hc : (R ⋆ region p 8) m := by fperm h
  obtain ⟨mRest, mSlot, hu, hd, hR, hS⟩ := sep_iff.mp hc
  exact ⟨mRest, sep_iff.mpr ⟨mRest, mSlot, hu, hd, rfl, hS⟩, hR⟩

private theorem cell64_to_reg8_sf {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell64 p v ⋆ R) m) : (region p 8 ⋆ R) m :=
  sep_mono (fun _ hx => ⟨Int.toBytes 8 v.toInt, Int.toBytes_length 8 _, hx.symm⟩) h

private theorem zext64_u16_ofNat_sf {n : Nat} (hn : n < 2 ^ 16) :
    BitVec.setWidth 64 (BitVec.ofNat 16 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem bsslMemcpyU8Spec_mono_sf (ro : RoState) : (bsslMemcpyU8Spec ro).Mono := by
  intro a m Q1 Q2 X1 X2 hQ _ h
  rcases h with ⟨h0, hq⟩ | ⟨hself, hreg, hq⟩ | ⟨bs, R, hlen, hm, hsrc, hcont⟩
  · exact Or.inl ⟨h0, hQ _ _ hq⟩
  · exact Or.inr (Or.inl ⟨hself, hreg, hQ _ _ hq⟩)
  · exact Or.inr (Or.inr ⟨bs, R, hlen, hm, hsrc, fun m' hm' => hQ _ _ (hcont m' hm')⟩)

-- preflight: allow-maxhb: explicit-cap streaming server record-feed loop WP proof
set_option maxHeartbeats 1200000 in
/-- Core loop helper for `bssl_tls13_server_feed_bytes_m7b` once `ctx` is valid and `dataLen` fits
in `read_buf`. -/
private theorem server_feed_m7b_main_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {failEmitSpec : Spec [i64, i32, i64, i64, i64, i8] [i32]}
    {srvStepSpec : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    {consumeSpec : Spec [i64, i64] []}
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit_cap" failEmitSpec)
    (hFailEmitMono : failEmitSpec.Mono)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hU16 : Γ.Has "sl_u16" (slU16Spec ro))
    (hSrvStep : Γ.Has "bssl_tls13_server_step_cap" srvStepSpec)
    (hSrvStepMono : srvStepSpec.Mono)
    (hConsume : Γ.Has "sl_consume_read_buf" consumeSpec)
    (hConsumeMono : consumeSpec.Mono)
    (ctxPtr dataPtr dataLen outPtr outLenPtr outCap : BitVec 64)
    (m : Mem 64) (Q : Post [i32]) (X : XPost)
    (houtNe : outLenPtr ≠ 0#64) (oldOut : BitVec 64) (R0 : Mem 64 → Prop)
    (hm0 : (cell64 outLenPtr oldOut ⋆ R0) m) (hctxNe : ctxPtr ≠ 0#64)
    (ctx : SSL_SERVER_CTX) (R : Mem 64 → Prop)
    (hmCtx : (Eq (ctx.At ctxPtr) ⋆ R) (Mem.storeInt m outLenPtr 8 (0#64).toInt))
    (hdead0 : ctx.hs.dead = 0#8) (hstNe : ctx.srv_state ≠ 255#32)
    (hrbNe : ctx.hs.read_buf ≠ 0#64)
    (hcap5 : 5 ≤ ctx.hs.read_buf_cap.toNat) (hdataOk : ¬(dataLen ≠ 0#64 ∧ dataPtr = 0#64))
    (hfitLen : dataLen.toNat ≤ (ctx.hs.read_buf_cap - ctx.hs.read_buf_len).toNat)
    (hrest1 :
      let m0 := Mem.storeInt m outLenPtr 8 (0#64).toInt
      if dataLen ≠ 0#64 then
        bsslMemcpyU8Spec ro (ctx.hs.read_buf + ctx.hs.read_buf_len, dataPtr, dataLen, ()) m0
          (fun () m1 =>
            ∃ (ctx1 : SSL_SERVER_CTX) (R1 : Mem 64 → Prop),
              (Eq (ctx1.At ctxPtr) ⋆ R1) m1 ∧
              let hs2 := { ctx1.hs with read_buf_len := ctx1.hs.read_buf_len + dataLen }
              let ctx2 := { ctx1 with hs := hs2 }
              ∀ m2, (Eq (ctx2.At ctxPtr) ⋆ R1) m2 →
                ∃ n, serverFeedLoopInv ro failEmitSpec srvStepSpec consumeSpec
                  ctxPtr outPtr outLenPtr outCap Q n 0#64 m2)
          (fun _ _ _ _ => False)
      else
        ∃ n, serverFeedLoopInv ro failEmitSpec srvStepSpec consumeSpec
          ctxPtr outPtr outLenPtr outCap Q n 0#64 m0) :
    Func.wpRoInd ro Γ Ψ bssl_tls13_server_feed_bytes_m7b_body
      (ctxPtr, dataPtr, dataLen, outPtr, outLenPtr, outCap, ()) m Q X := by
  dsimp only [Func.wpRoInd, bssl_tls13_server_feed_bytes_m7b_body]
  have hdead32 : BitVec.setWidth 32 ctx.hs.dead = 0#32 := by rw [hdead0]; decide
  sym =>
    fsteps_nogrp; ftactic =>
      rename_i m0 hm0' _
      have hmCtx0 : (Eq (ctx.At ctxPtr) ⋆ R) m0 := hmCtx
      clear hm0 hm0' hmCtx
      sym =>
        fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
        fstep; fstep; fstep; fstep; fstep; fstep; fstep; fstep
        fstep
        ftactic =>
          have hMain : J () m0 := by
            apply hJ () m0
            sym =>
              fstep; fstep; fstep; fstep; fstep; fstep; fstep
              ftactic =>
              refine FC.Head.wpRoInd_join_group (ts := [])
                (fun () m2 =>
                  ∃ n0, serverFeedLoopInv ro failEmitSpec srvStepSpec consumeSpec
                    ctxPtr outPtr outLenPtr outCap Q n0 0#64 m2) ?_ ?_
              · rintro _ ⟨⟩ m2 ⟨n0, hinv0⟩
                refine FC.Head.wpRoInd_join_group (ts := [i64])
                  (fun (tot, ()) me =>
                    ∃ (curOut : BitVec 64) (Ro : Mem 64 → Prop),
                      (cell64 outLenPtr curOut ⋆ Ro) me ∧
                      ∀ m', (cell64 outLenPtr tot ⋆ Ro) m' → Q (1#32, ()) m') ?_ ?_
                · rintro _ ⟨tot, ⟨⟩⟩ me ⟨curOut, Ro, hme, hQe⟩
                  sym => fsteps; ftactic => framecalc
                · intro Jbr hJbr
                  refine aead_wpRoInd_loop1 (ts := [i64])
                    (fun k xs ml =>
                      serverFeedLoopInv ro failEmitSpec srvStepSpec consumeSpec
                        ctxPtr outPtr outLenPtr outCap Q k xs.1 ml) ?_ ?_
                  · rintro JL k ⟨totalOut, ⟨⟩⟩ ml ih hinvK
                    cases k with
                    | zero =>
                      rcases hinvK with ⟨ctxL, RL, hstop, hml, hFin⟩
                      rcases hstop with hlt5 | hst5
                      · have hlt5N : ctxL.hs.read_buf_len.toNat < 5 := by
                          simpa [BitVec.ult] using hlt5
                        sym => fsteps_nogrp; ftactic => exact hFin
                      · by_cases hlt5 : ctxL.hs.read_buf_len.toNat < 5
                        · sym => fsteps_nogrp; ftactic => exact hFin
                        · sym => fsteps_nogrp; ftactic => exact hFin
                    | succ k' =>
                      rcases hinvK with ⟨ctxL, RL, hml, hstep⟩
                      by_cases hstop :
                          ctxL.hs.read_buf_len.ult 5#64 = true ∨ ctxL.srv_state = 5#32
                      · rw [ite_eq_left hstop] at hstep
                        rcases hstop with hlt5 | hst5
                        · have hlt5N : ctxL.hs.read_buf_len.toNat < 5 := by
                            simpa [BitVec.ult] using hlt5
                          sym => fsteps_nogrp; ftactic => exact hstep
                        · by_cases hlt5 : ctxL.hs.read_buf_len.toNat < 5
                          · sym => fsteps_nogrp; ftactic => exact hstep
                          · sym => fsteps_nogrp; ftactic => exact hstep
                      · rw [ite_eq_right hstop] at hstep
                        rcases hstep with ⟨b0, b1, hRd, hrestL⟩
                        have hge5 : 5 ≤ ctxL.hs.read_buf_len.toNat := by
                          have h : ¬ctxL.hs.read_buf_len.ult 5#64 = true :=
                            fun x => hstop (Or.inl x)
                          simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h; omega
                        have hstNe5 : ctxL.srv_state ≠ 5#32 := fun h => hstop (Or.inr h)
                        let rbodyN := b0.toNat * 256 + b1.toNat
                        have hlt16 : rbodyN < 2 ^ 16 := by
                          have := UInt8.toNat_lt b0; have := UInt8.toNat_lt b1; omega
                        have hz : BitVec.setWidth 64 (BitVec.ofNat 16 rbodyN) =
                            BitVec.ofNat 64 rbodyN := zext64_u16_ofNat_sf hlt16
                        let remCap : BitVec 64 :=
                          if outPtr ≠ 0#64 ∧ totalOut.ule outCap then outCap - totalOut else 0#64
                        let dst : BitVec 64 :=
                          if outPtr ≠ 0#64 then outPtr + totalOut else 0#64
                        sym =>
                          fsteps_nogrp; ftactic =>
                            refine wpRoInd_call_m hU16 ⟨b0, b1, hRd, ?_⟩
                            sym =>
                              fstep; ftactic =>
                                refine FC.Head.wpRoInd_join_group (ts := [i64])
                                  (fun (rcV, ()) mA => rcV = remCap ∧ mA = ml) ?_ ?_
                                · rintro _ ⟨rcV, ⟨⟩⟩ mA ⟨rfl, hmEqA⟩
                                  subst hmEqA
                                  refine FC.Head.wpRoInd_join_group (ts := [i64])
                                    (fun (dV, ()) mB => dV = dst ∧ mB = mA) ?_ ?_
                                  · rintro _ ⟨dV, ⟨⟩⟩ mB ⟨rfl, hmEqB⟩
                                    subst hmEqB
                                    refine FC.Head.head_wpRoInd_stackalloc_direct
                                      ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
                                    intro stepPtr segS _ hSL _ mS hmSeq done hdone
                                    have hmS : ((Eq (ctxL.At ctxPtr) ⋆ RL) ⋆
                                        bytes stepPtr segS) mS :=
                                      sep_mono (fun _ h => h ▸ hml) hmSeq
                                    have haddr0 :
                                        stepPtr + BitVec.signExtend 64 (0 : BitVec 32) *
                                          (8 : BitVec 64) = stepPtr := by simp
                                    by_cases hovfR : 16704 < rbodyN
                                    · rw [ite_eq_left hovfR] at hrestL
                                      clear hmSeq
                                      have hovfN : 16704 < (BitVec.setWidth 64
                                          (BitVec.ofNat 16 rbodyN)).toNat := by
                                        rw [hz, BitVec.toNat_ofNat,
                                          Nat.mod_eq_of_lt (by omega : rbodyN < 2 ^ 64)]
                                        exact hovfR
                                      let ap32 : BitVec 32 :=
                                        if ctxL.hs.write_aead.ctx.aead = 0#64 then 1#32 else 0#32
                                      have hapTrunc : BitVec.setWidth 8 ap32 =
                                          if ctxL.hs.write_aead.ctx.aead = 0#64 then 1#8
                                          else 0#8 := by
                                        dsimp only [ap32]; split <;> decide
                                      sym =>
                                        fstep; fstep; fstep; fstep; fstep; fstep; fstep
                                        ftactic =>
                                          rename_i mS1 hmS1
                                          refine FC.Head.wpRoInd_join_group (ts := [i32])
                                            (fun (apV, ()) mAp => apV = ap32 ∧ mAp = mS1) ?_ ?_
                                          · rintro _ ⟨apV, ⟨⟩⟩ mAp ⟨rfl, hmApEq⟩
                                            subst hmApEq
                                            have hmS1' : (cell64 stepPtr 0#64 ⋆
                                                Eq (ctxL.At ctxPtr) ⋆ RL) mS1 := by
                                              dsimp only [SSL_SERVER_CTX.At]; framecalc using hmS1
                                            sym =>
                                              fsteps_nogrp; ftactic =>
                                                refine wpRoInd_call_m hFailEmit
                                                  (hFailEmitMono _ _ _ _ _ _ ?_
                                                    (fun _ _ _ _ hf => False.elim hf)
                                                    (by dsimp only [vals, Arg.val]
                                                        rw [haddr0, hapTrunc]
                                                        exact hrestL stepPtr mS1 hmS1'))
                                                rintro ⟨arc, ⟨⟩⟩ m2
                                                  ⟨ctx2, stepOut, curOut, R2, hm2, hQ2⟩
                                                dsimp only at hQ2
                                                have hm2' : (Eq (ctx2.At ctxPtr) ⋆
                                                    cell64 (stepPtr + BitVec.signExtend 64
                                                      (0 : BitVec 32) * (8 : BitVec 64)) stepOut ⋆
                                                    cell64 outLenPtr curOut ⋆ R2) m2 := by
                                                  rw [haddr0]; exact hm2
                                                clear hm2
                                                let total' :=
                                                  if stepOut.ule remCap then totalOut + stepOut
                                                  else totalOut
                                                sym =>
                                                  fstep; fstep; ftactic =>
                                                    rename_i m2d hm2d
                                                    let ctxD := { ctx2 with srv_state := 255#32 }
                                                    have hm2d' : (Eq (ctxD.At ctxPtr) ⋆
                                                        cell64 (stepPtr + BitVec.signExtend 64
                                                          (0 : BitVec 32) * (8 : BitVec 64))
                                                          stepOut ⋆
                                                        cell64 outLenPtr curOut ⋆ R2) m2d := by
                                                      dsimp only [ctxD, SSL_SERVER_CTX.At]
                                                      framecalc using hm2d
                                                    clear hm2d
                                                    refine FC.Head.wpRoInd_join_group (ts := [i64])
                                                      (fun (tV, ()) mT => tV = total' ∧ mT = m2d)
                                                      ?_ ?_
                                                    · rintro _ ⟨tV, ⟨⟩⟩ mT ⟨rfl, hmTEq⟩
                                                      subst hmTEq
                                                      sym => fsteps; ftactic =>
                                                        rename_i m3 hm3
                                                        obtain ⟨mRest, hUnw, hR⟩ := unwind_slot8_sf
                                                          (cell64_to_reg8_sf (by
                                                            rw [haddr0] at hm3
                                                            dsimp only [ctxD, SSL_SERVER_CTX.At]
                                                            fperm hm3 : (cell64 stepPtr stepOut ⋆
                                                              (Eq (ctxD.At ctxPtr) ⋆
                                                                cell64 outLenPtr total' ⋆ R2)) m3))
                                                        exact ⟨mRest, hUnw, hQ2 mRest hR⟩
                                                    · intro Jt hJt
                                                      by_cases hleC : stepOut.ule remCap = true
                                                      · have hleCN : stepOut.toNat ≤ remCap.toNat :=
                                                          by simpa [BitVec.ule] using hleC
                                                        sym => fsteps; ftactic =>
                                                          exact ⟨by dsimp only [total']
                                                                    rw [ite_eq_left hleC], rfl⟩
                                                      · have hgtCN : remCap.toNat < stepOut.toNat :=
                                                          by simp only [BitVec.ule,
                                                               decide_eq_true_eq] at hleC; omega
                                                        sym => fsteps; ftactic =>
                                                          exact ⟨by dsimp only [total']
                                                                    rw [ite_eq_right hleC], rfl⟩
                                          · intro Jap hJap
                                            by_cases haead : ctxL.hs.write_aead.ctx.aead = 0#64
                                            · sym => fsteps; ftactic =>
                                                exact ⟨by dsimp only [ap32]
                                                          rw [ite_eq_left haead]; rfl, rfl⟩
                                            · sym => fsteps; ftactic =>
                                                exact ⟨by dsimp only [ap32]
                                                          rw [ite_eq_right haead]; rfl, rfl⟩
                                    · rw [ite_eq_right hovfR] at hrestL
                                      let rlen : BitVec 64 := 5#64 + BitVec.ofNat 64 rbodyN
                                      have hnotOvfN : (BitVec.setWidth 64
                                          (BitVec.ofNat 16 rbodyN)).toNat ≤ 16704 := by
                                        rw [hz, BitVec.toNat_ofNat,
                                          Nat.mod_eq_of_lt (by omega : rbodyN < 2 ^ 64)]; omega
                                      by_cases hshort : ctxL.hs.read_buf_len.ult rlen = true
                                      · rw [ite_eq_left hshort] at hrestL
                                        have hshortN : ctxL.hs.read_buf_len.toNat <
                                            (5#64 + BitVec.setWidth 64
                                              (BitVec.ofNat 16 rbodyN)).toNat := by
                                          rw [hz]; dsimp only [rlen] at hshort
                                          simpa [BitVec.ult] using hshort
                                        sym =>
                                          fsteps_nogrp; ftactic =>
                                            rename_i mS1 hmSeq1 _ _
                                            have hUnw : (Eq mB ⋆ region stepPtr 8) mS1 := by
                                              have hreg : (region stepPtr 8 ⋆ Eq mB) mS1 :=
                                                cell64_to_reg8_sf (v := 0#64) (by
                                                  change (Eq mB ⋆ cell64 stepPtr 0#64) mS1 at hmSeq1
                                                  fperm hmSeq1)
                                              fperm hreg
                                            refine ⟨mB, hUnw, ?_⟩
                                            sym => fsteps_nogrp; ftactic => exact hrestL
                                      · rw [ite_eq_right hshort] at hrestL
                                        clear hmSeq
                                        have hfitRlen : (5#64 + BitVec.setWidth 64
                                            (BitVec.ofNat 16 rbodyN)).toNat ≤
                                            ctxL.hs.read_buf_len.toNat := by
                                          rw [hz]; dsimp only [rlen] at hshort
                                          simp only [BitVec.ult, decide_eq_true_eq] at hshort
                                          omega
                                        sym =>
                                          fsteps_nogrp; ftactic =>
                                            rename_i mS1 hmS1 _
                                            have hmS1' : (cell64 stepPtr 0#64 ⋆
                                                Eq (ctxL.At ctxPtr) ⋆ RL) mS1 := by
                                              dsimp only [SSL_SERVER_CTX.At]; framecalc using hmS1
                                            refine wpRoInd_call_m hSrvStep
                                              (hSrvStepMono _ _ _ _ _ _ ?_
                                                (fun _ _ _ _ hf => False.elim hf)
                                                (by dsimp only [vals, Arg.val]; rw [haddr0, hz]
                                                    exact hrestL stepPtr mS1 hmS1'))
                                            rintro ⟨rc, ⟨⟩⟩ m2 hCons
                                            refine wpRoInd_call_m hConsume
                                              (hConsumeMono _ _ _ _ _ _ ?_
                                                (fun _ _ _ _ hf => False.elim hf)
                                                (by dsimp only [vals, Arg.val]; rw [hz]
                                                    exact hCons))
                                            rintro ⟨⟩ m3 ⟨stepOut, R3, hm3, hrest3⟩
                                            dsimp only at hrest3
                                            have hm3' : (cell64
                                                (stepPtr + BitVec.signExtend 64 (0 : BitVec 32) *
                                                  (8 : BitVec 64)) stepOut ⋆ R3) m3 := by
                                              rw [haddr0]; exact hm3
                                            clear hm3
                                            let total' :=
                                              if stepOut.ule remCap then totalOut + stepOut
                                              else totalOut
                                            refine FC.Head.wpRoInd_join_group (ts := [i64])
                                              (fun (tV, ()) mT => tV = total' ∧ mT = m3) ?_ ?_
                                            · rintro _ ⟨tV, ⟨⟩⟩ mT ⟨rfl, hmTEq⟩
                                              subst hmTEq
                                              by_cases hneg : rc.slt 0#32 = true
                                              · rw [ite_eq_left hneg] at hrest3
                                                rcases hrest3 with ⟨curOut, R4, hm3b, hQ4⟩
                                                clear hm3'
                                                have hm3b' : (cell64
                                                    (stepPtr + BitVec.signExtend 64
                                                      (0 : BitVec 32) * (8 : BitVec 64))
                                                    stepOut ⋆
                                                    cell64 outLenPtr curOut ⋆ R4) mT := by
                                                  rw [haddr0]; exact hm3b
                                                clear hm3b
                                                sym => fsteps; ftactic =>
                                                  rename_i m4 hm4
                                                  obtain ⟨mRest, hUnw, hR⟩ := unwind_slot8_sf
                                                    (cell64_to_reg8_sf (by
                                                      rw [haddr0] at hm4
                                                      fperm hm4 : (cell64 stepPtr stepOut ⋆
                                                        (cell64 outLenPtr total' ⋆ R4)) m4))
                                                  exact ⟨mRest, hUnw, hQ4 mRest hR⟩
                                              · rw [ite_eq_right hneg] at hrest3
                                                sym =>
                                                  fsteps_nogrp; ftactic =>
                                                    obtain ⟨mRest, hUnw, hR⟩ := unwind_slot8_sf
                                                      (cell64_to_reg8_sf (by
                                                        rw [haddr0] at hm3'; exact hm3'))
                                                    refine ⟨mRest, hUnw, ?_⟩
                                                    sym => fsteps_nogrp; ftactic =>
                                                      exact ih k' (total', ()) mRest
                                                        (Nat.lt_succ_self _) (hrest3 mRest hR)
                                            · intro Jt hJt
                                              by_cases hleC : stepOut.ule remCap = true
                                              · have hleCN : stepOut.toNat ≤ remCap.toNat := by
                                                  simpa [BitVec.ule] using hleC
                                                sym => fsteps; ftactic =>
                                                  exact ⟨by dsimp only [total']
                                                            rw [ite_eq_left hleC], rfl⟩
                                              · have hgtCN : remCap.toNat < stepOut.toNat := by
                                                  simp only [BitVec.ule,
                                                    decide_eq_true_eq] at hleC; omega
                                                sym => fsteps; ftactic =>
                                                  exact ⟨by dsimp only [total']
                                                            rw [ite_eq_right hleC], rfl⟩
                                  · intro Jd hJd
                                    by_cases ho0 : outPtr = 0#64
                                    · sym => fsteps; ftactic =>
                                        exact ⟨by dsimp only [dst]
                                                  rw [ite_eq_right (by simp [ho0])]; rfl, rfl⟩
                                    · sym => fsteps; ftactic =>
                                        exact ⟨by dsimp only [dst]; rw [ite_eq_left ho0], rfl⟩
                                · intro Jrc hJrc
                                  by_cases hrcOk : outPtr ≠ 0#64 ∧ totalOut.ule outCap = true
                                  · rcases hrcOk with ⟨hoNe, hleC⟩
                                    have hleCN : totalOut.toNat ≤ outCap.toNat := by
                                      simpa [BitVec.ule] using hleC
                                    sym => fsteps; ftactic =>
                                      exact ⟨by dsimp only [remCap]
                                                rw [ite_eq_left ⟨hoNe, hleC⟩], rfl⟩
                                  · by_cases ho0 : outPtr = 0#64
                                    · sym => fsteps; ftactic =>
                                        exact ⟨by dsimp only [remCap]
                                                  rw [ite_eq_right hrcOk]; rfl, rfl⟩
                                    · have hgtC : outCap.toNat < totalOut.toNat := by
                                        have h : ¬totalOut.ule outCap = true :=
                                          fun x => hrcOk ⟨ho0, x⟩
                                        simp only [BitVec.ule, decide_eq_true_eq] at h; omega
                                      sym => fsteps; ftactic =>
                                        exact ⟨by dsimp only [remCap]
                                                  rw [ite_eq_right hrcOk]; rfl, rfl⟩
                  · intro JL hJL
                    sym => fsteps_nogrp; ftactic => exact hJL n0 (0#64, ()) m2 hinv0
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
                        (bsslMemcpyU8Spec_mono_sf ro _ _ _ _ _ _ ?_
                          (fun _ _ _ _ hf => False.elim hf) hrest1)
                      rintro ⟨⟩ m1 ⟨ctx1, R1, hm1, hpost1⟩
                      sym =>
                        fsteps_nogrp; ftactic =>
                          rename_i m2 hm2
                          let hs2 := { ctx1.hs with read_buf_len := ctx1.hs.read_buf_len + dataLen }
                          let ctx2 := { ctx1 with hs := hs2 }
                          have hm2' : (Eq (ctx2.At ctxPtr) ⋆ R1) m2 := by
                            dsimp only [ctx2, hs2, SSL_SERVER_CTX.At]; framecalc using hm2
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
/-- WP soundness proof for `bssl_tls13_server_feed_bytes_m7b` against
`bsslTls13ServerFeedBytesM7bSpec`. -/
public theorem bssl_tls13_server_feed_bytes_m7b_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {failEmitSpec : Spec [i64, i32, i64, i64, i64, i8] [i32]}
    {srvStepSpec : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    {consumeSpec : Spec [i64, i64] []}
    (hFailEmit : Γ.Has "bssl_tls13_fail_emit_cap" failEmitSpec)
    (hFailEmitMono : failEmitSpec.Mono)
    (hMemcpy : Γ.Has "bssl_memcpy_u8" (bsslMemcpyU8Spec ro))
    (hU16 : Γ.Has "sl_u16" (slU16Spec ro))
    (hSrvStep : Γ.Has "bssl_tls13_server_step_cap" srvStepSpec)
    (hSrvStepMono : srvStepSpec.Mono)
    (hConsume : Γ.Has "sl_consume_read_buf" consumeSpec)
    (hConsumeMono : consumeSpec.Mono) :
    ∀ xs m Q X, bsslTls13ServerFeedBytesM7bSpec ro failEmitSpec srvStepSpec consumeSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_server_feed_bytes_m7b_body xs m Q X := by
  rintro ⟨ctxPtr, dataPtr, dataLen, outPtr, outLenPtr, outCap, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_tls13_server_feed_bytes_m7b_body,
    bsslTls13ServerFeedBytesM7bSpec] at hpre ⊢
  by_cases hout0 : outLenPtr = 0#64
  · subst hout0; rw [ite_eq_left rfl] at hpre
    by_cases hctx0 : ctxPtr = 0#64
    · subst hctx0; sym => fsteps
    · sym => fsteps
  · rw [ite_eq_right hout0] at hpre
    rcases hpre with ⟨oldOut, R0, hm0, hrest0⟩
    by_cases hctx0 : ctxPtr = 0#64
    · subst hctx0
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
      rw [ite_eq_right hctx0] at h1
      rcases h1 with ⟨ctx, R, hmCtx, hrest1⟩
      by_cases hbad : ctx.hs.dead ≠ 0#8 ∨ ctx.srv_state = 255#32 ∨ ctx.hs.read_buf = 0#64 ∨
          ctx.hs.read_buf_cap.ult 5#64 = true ∨ (dataLen ≠ 0#64 ∧ dataPtr = 0#64)
      · rw [ite_eq_left hbad] at hrest1
        sym =>
          fsteps_nogrp; ftactic =>
            rename_i m0 hm0' _
            have hmCtx0 : (Eq (ctx.At ctxPtr) ⋆ R) m0 := hmCtx
            have hQ0 : Q (-80#32, ()) m0 := hrest1
            clear hm0 hm0' hmCtx hrest1
            by_cases hd : ctx.hs.dead = 0#8
            · have hd32 : BitVec.setWidth 32 ctx.hs.dead = 0#32 := by rw [hd]; decide
              by_cases hst : ctx.srv_state = 255#32
              · sym => fsteps
              · by_cases hrb : ctx.hs.read_buf = 0#64
                · sym => fsteps
                · by_cases hcap : ctx.hs.read_buf_cap.ult 5#64 = true
                  · have h5 : ctx.hs.read_buf_cap.toNat < 5 := by simpa [BitVec.ult] using hcap
                    sym => fsteps
                  · have h5 : 5 ≤ ctx.hs.read_buf_cap.toNat := by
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
            · have hd32 : BitVec.setWidth 32 ctx.hs.dead ≠ 0#32 := (bv8_zext32_ne_zero _).mpr hd
              sym => fsteps
      · rw [ite_eq_right hbad] at hrest1
        have hdead0 : ctx.hs.dead = 0#8 := Classical.byContradiction fun h => hbad (Or.inl h)
        have hdead32 : BitVec.setWidth 32 ctx.hs.dead = 0#32 := by rw [hdead0]; decide
        have hstNe : ctx.srv_state ≠ 255#32 := fun h => hbad (Or.inr (Or.inl h))
        have hrbNe : ctx.hs.read_buf ≠ 0#64 := fun h => hbad (Or.inr (Or.inr (Or.inl h)))
        have hcap5 : 5 ≤ ctx.hs.read_buf_cap.toNat := by
          have h : ¬ctx.hs.read_buf_cap.ult 5#64 = true :=
            fun x => hbad (Or.inr (Or.inr (Or.inr (Or.inl x))))
          simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h; omega
        have hdataOk : ¬(dataLen ≠ 0#64 ∧ dataPtr = 0#64) :=
          fun x => hbad (Or.inr (Or.inr (Or.inr (Or.inr x))))
        by_cases hovf : (ctx.hs.read_buf_cap - ctx.hs.read_buf_len).ult dataLen = true
        · rw [ite_eq_left hovf] at hrest1
          have hovfN : (ctx.hs.read_buf_cap - ctx.hs.read_buf_len).toNat < dataLen.toNat := by
            simpa [BitVec.ult] using hovf
          have hdlNe : dataLen ≠ 0#64 := fun h => by subst h; simp at hovfN
          have hdNe : dataPtr ≠ 0#64 := fun h => hdataOk ⟨hdlNe, h⟩
          have hdlPos : 0 < dataLen.toNat :=
            Classical.byContradiction fun h => hdlNe (BitVec.eq_of_toNat_eq (by simp; omega))
          sym =>
            fsteps_nogrp; ftactic =>
              rename_i m0 hm0' _
              have hmCtx0 : (Eq (ctx.At ctxPtr) ⋆ R) m0 := hmCtx
              clear hm0 hm0' hmCtx
              by_cases haead : ctx.hs.write_aead.ctx.aead = 0#64
              · rw [ite_eq_left haead] at hrest1
                have hf0 : failEmitSpec (ctxPtr, 22#32, outPtr, outLenPtr, outCap, 1#8, ()) m0
                    (fun (arc, ()) m1 => ∃ (ctx1 : SSL_SERVER_CTX) (R1 : Mem 64 → Prop),
                      (Eq (ctx1.At ctxPtr) ⋆ R1) m1 ∧
                      ∀ m2, (Eq (({ ctx1 with srv_state := 255#32 }).At ctxPtr) ⋆ R1) m2 →
                        Q (arc, ()) m2) (fun _ _ _ _ => False) := hrest1
                sym =>
                  fsteps; ftactic =>
                    refine wpRoInd_call_m hFailEmit
                      (hFailEmitMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) hf0)
                    rintro ⟨arc, ⟨⟩⟩ m1 ⟨ctx1, R1, hm1, hQ1⟩
                    sym => fsteps; ftactic => framecalc
              · rw [ite_eq_right haead] at hrest1
                have hf0 : failEmitSpec (ctxPtr, 22#32, outPtr, outLenPtr, outCap, 0#8, ()) m0
                    (fun (arc, ()) m1 => ∃ (ctx1 : SSL_SERVER_CTX) (R1 : Mem 64 → Prop),
                      (Eq (ctx1.At ctxPtr) ⋆ R1) m1 ∧
                      ∀ m2, (Eq (({ ctx1 with srv_state := 255#32 }).At ctxPtr) ⋆ R1) m2 →
                        Q (arc, ()) m2) (fun _ _ _ _ => False) := hrest1
                sym =>
                  fsteps; ftactic =>
                    refine wpRoInd_call_m hFailEmit
                      (hFailEmitMono _ _ _ _ _ _ ?_ (fun _ _ _ _ hf => False.elim hf) hf0)
                    rintro ⟨arc, ⟨⟩⟩ m1 ⟨ctx1, R1, hm1, hQ1⟩
                    sym => fsteps; ftactic => framecalc
        · rw [ite_eq_right hovf] at hrest1
          have hfitLen : dataLen.toNat ≤ (ctx.hs.read_buf_cap - ctx.hs.read_buf_len).toNat := by
            simp only [BitVec.ult, decide_eq_true_eq] at hovf; omega
          exact server_feed_m7b_main_wp ro Γ Ψ hFailEmit hFailEmitMono hMemcpy hU16 hSrvStep
            hSrvStepMono hConsume hConsumeMono ctxPtr dataPtr dataLen outPtr outLenPtr outCap
            m Q X hout0 oldOut R0 hm0 hctx0 ctx R hmCtx hdead0 hstNe hrbNe hcap5 hdataOk
            hfitLen hrest1

#assert_std3 bssl_tls13_server_feed_bytes_m7b_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
