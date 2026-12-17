/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509.DerHelpers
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
# FrameCalc V2.9 WP Proof of `bssl_rsa_parse_der_uint_bytes`

Proves `bssl_rsa_parse_der_uint_bytes_wp` against `bsslRsaParseDerUintBytesSpec ro`: parses a
strict DER unsigned `INTEGER` (`0x02`) via `bssl_der_get_tlv`, rejecting empty, negative
(`b0 & 0x80 ≠ 0`), and non-minimal leading zero (`0x00` followed by `< 0x80`), stripping a single
minimal sign-padding `0x00`, matching `Ref.RsaPss.parseDerUintBytes`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Rsa.RsaPss
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.X509.X509
open scoped LeanQbe.T.FC

private theorem uint_frame_lift_sep {ro : RoState} {m m1 : Mem 64} {P R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8}
    (hdisj : m.inter ro.mem = ∅ → m1.inter ro.mem = ∅)
    (hr : RsaFrameBytesReadable ro m R p bs) :
    X509FrameBytesReadable ro m1 (P ⋆ R) p bs := by
  rcases hr with hram | ⟨hd, Rro, hro⟩
  · left; intro mr hmr
    rcases sep_iff.mp hmr with ⟨mA, mB, hu, hdj, _, hR⟩
    obtain ⟨R', hmB⟩ := hram mB hR
    exact ⟨R' ⋆ Eq mA, by
      have h1 : (Eq mA ⋆ (Eq (bs.At p) ⋆ R')) mr := sep_iff.mpr ⟨mA, mB, hu, hdj, rfl, hmB⟩
      fperm h1⟩
  · exact Or.inr ⟨hdisj hd, Rro, hro⟩

private theorem u8_and80_iff_zext32 (b : UInt8) :
    ((BitVec.setWidth 32 b.toBitVec &&& (128 : BitVec 32)) = 0#32) ↔ (b &&& 0x80) = 0 := by
  have h128 : (128 : BitVec 32) = BitVec.setWidth 32 (0x80 : UInt8).toBitVec := by decide
  have heq : (BitVec.setWidth 32 b.toBitVec &&& (128 : BitVec 32)) =
      BitVec.setWidth 32 (b &&& 0x80).toBitVec := by
    rw [h128]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_zext_toNat (by decide), bv_zext_toNat (by decide),
      bv_zext_toNat (by decide)]; rfl
  rw [heq]
  constructor
  · intro h; exact UInt8.toBitVec_inj.mp (by
      have := congrArg BitVec.toNat h
      rw [bv_zext_toNat (by decide)] at this
      exact BitVec.eq_of_toNat_eq this)
  · intro h; rw [h]; rfl

private theorem region16_to_two_cell64 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 16 ⋆ R) m) :
    ∃ (v0 v1 : BitVec 64), (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ R) m := by
  obtain ⟨xs, hlen, harr⟩ := region_to_array64 2 p R m (by decide) hm
  rcases xs with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;> try (simp at hlen; done)
  simp only [array64, sep_emp] at harr
  exact ⟨v0, v1, by fperm harr⟩

/-- FrameCalc V2.9 WP proof for `bssl_rsa_parse_der_uint_bytes`. -/
public theorem bssl_rsa_parse_der_uint_bytes_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hDer : Γ.Has "bssl_der_get_tlv" (bsslDerGetTlvSpec ro)) :
    ∀ a m Q X, bsslRsaParseDerUintBytesSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_rsa_parse_der_uint_bytes_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_rsa_parse_der_uint_bytes_body
  dsimp only [bsslRsaParseDerUintBytesSpec] at hspec
  by_cases hc0 : cbsPtr = 0#64
  · subst hc0; rw [ite_eq_left (Or.inl rfl)] at hspec; sym => fsteps_nogrp
  by_cases ho0 : outPtr = 0#64
  · subst ho0; rw [ite_eq_left (Or.inr rfl)] at hspec; sym => fsteps_nogrp
  rw [ite_eq_right (by intro h; rcases h with h | h; exact hc0 h; exact ho0 h)] at hspec
  rcases hspec with ⟨cbs, bs, R, ⟨hLenEq, hbsLt⟩, hDataNe, hNull, hmCbs, hrBs, hMatch⟩
  have hbsLen : bs.length = cbs.len.toNat := by
    rw [hLenEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbsLt]
  have hsext0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  have hsext1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
  sym => fstep; fstep; fstep; fstep; tactic =>
    refine wpRoInd_sa_cbs_zero (H := Eq (cbs.At cbsPtr) ⋆ region outPtr 16 ⋆ R) hmCbs
      fun rawPtr m1 hm1 hDisj1 hNull1 done hdone => ?_
    obtain ⟨_, hrawNe⟩ := hNull1 hNull
    have hm1' : (Eq (cbs.At cbsPtr) ⋆ region rawPtr 16 ⋆ (region outPtr 16 ⋆ R)) m1 := by
      fperm hm1
    have hfb1 : X509FrameBytesReadable ro m1 (region outPtr 16 ⋆ R) cbs.data bs :=
      uint_frame_lift_sep hDisj1 hrBs
    have hTag2 :
        UInt8.ofBitVec (Arg.var (t := i8) (BitVec.setWidth 8 (2 : BitVec 32))).val = 0x02 :=
      rfl
    sym => fstep; tactic =>
      refine wpRoInd_call_der_get_tlv hDer hc0 hrawNe hDataNe hbsLen hm1' hfb1
        (fun hNone => ?_)
        (fun raw rest m2 hSome _ hSum hRawEq _ hm2 _ _ hfbRaw => ?_)
      · -- derGetTlv bs 0x02 = none
        rw [hTag2] at hNone
        have hpNone : parseDerUintBytes bs = none := by unfold parseDerUintBytes; rw [hNone]
        rw [hpNone] at hMatch
        have hregC : ((region cbsPtr 16 ⋆ region outPtr 16 ⋆ R) ⋆ region rawPtr 16) m1 := by
          have h1 := cbs_At_to_region (p := cbsPtr) (by fperm hm1')
          fperm h1
        sym => fsteps_nogrp; tactic =>
          exact hdone (0#32, ()) m1 (region cbsPtr 16 ⋆ region outPtr 16 ⋆ R) hregC
            fun m' hm' => by sym => fsteps_nogrp; tactic => exact hm'
      · -- derGetTlv bs 0x02 = some (raw, rest)
        rw [hTag2] at hSome
        let hdr := bs.length - (raw.length + rest.length)
        let cbs' : CBS :=
          { data := cbs.data + BitVec.ofNat 64 hdr + BitVec.ofNat 64 raw.length
            len := BitVec.ofNat 64 rest.length }
        let rawCbs : CBS :=
          { data := cbs.data + BitVec.ofNat 64 hdr
            len := BitVec.ofNat 64 raw.length }
        have hrawLt : raw.length < 2 ^ 64 := by omega
        have hrestLt : rest.length < 2 ^ 64 := by omega
        have hrawLenBv : (BitVec.ofNat 64 raw.length).toNat = raw.length := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrawLt]
        have hldRawLen : loadVal (roLoadMem ro.mem m2) i64 (rawPtr + 8#64) =
            some (BitVec.ofNat 64 raw.length) := load_cbs_len_ro (p := rawPtr) (by fperm hm2)
        have hldRawData : loadVal (roLoadMem ro.mem m2) i64 rawPtr =
            some (cbs.data + BitVec.ofNat 64 hdr) := load_cbs_data_ro (p := rawPtr) (by fperm hm2)
        have hfailUnwind : parseDerUintBytes bs = none →
            done (0#32, ()) m2 := fun hpNone => by
          rw [hpNone] at hMatch
          have h1 := cbs_At_to_region (p := cbsPtr) (by fperm hm2 : (Eq (cbs'.At cbsPtr) ⋆ _) m2)
          have h2 := cbs_At_to_region (p := rawPtr) (by fperm h1 : (Eq (rawCbs.At rawPtr) ⋆ _) m2)
          exact hdone (0#32, ()) m2 (region cbsPtr 16 ⋆ region outPtr 16 ⋆ R) (by fperm h2)
            fun m' hm' => by sym => fsteps_nogrp; tactic => exact hm'
        have hrawRead : BytesReadable ro m2 (cbs.data + BitVec.ofNat 64 hdr) raw :=
          bytesReadable_of_frame (by fperm hm2) hfbRaw
        have hcbs'Data : cbs'.data = cbs.data + BitVec.ofNat 64 (bs.length - rest.length) := by
          dsimp only [cbs', hdr]
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, show bs.length - (raw.length + rest.length) +
            raw.length = bs.length - rest.length by omega]
        cases hraw : raw with
        | nil =>
          have hpNone : parseDerUintBytes bs = none := by
            unfold parseDerUintBytes; rw [hSome, hraw]
          have hlen0 : BitVec.ofNat 64 raw.length = 0#64 := by rw [hraw]; rfl
          sym => fsteps_nogrp; tactic => exact hfailUnwind hpNone
        | cons b0 tail =>
          have hrawPos : 0 < raw.length := by rw [hraw]; simp
          have hlenNe0 : BitVec.ofNat 64 raw.length ≠ 0#64 := fun h => by
            have := congrArg BitVec.toNat h; rw [hrawLenBv] at this
            change raw.length = 0 at this; omega
          have hldB0 : loadVal (roLoadMem ro.mem m2) i8
              (cbs.data + BitVec.ofNat 64 hdr + 0#64) = some b0.toBitVec := by
            have h := load_byte_of_bytesReadable hrawRead hrawPos hrawLt
            simpa [hraw] using h
          sym => fsteps_nogrp; tactic =>
            refine ⟨b0.toBitVec, by rwa [hsext0], ?_⟩
            by_cases hneg : (b0 &&& 0x80) ≠ 0
            · have hne32 : (BitVec.setWidth 32 b0.toBitVec &&& (128 : BitVec 32)) ≠ 0#32 :=
                mt (u8_and80_iff_zext32 b0).mp hneg
              have hpNone : parseDerUintBytes bs = none := by
                unfold parseDerUintBytes; rw [hSome, hraw]
                cases tail with
                | nil => simp [bne_iff_ne.mpr hneg]
                | cons _ _ => simp [bne_iff_ne.mpr hneg]
              sym => fsteps_nogrp; tactic => exact hfailUnwind hpNone
            · have hpos80 : (b0 &&& 0x80) = 0 := Classical.not_not.mp hneg
              have heq32 : (BitVec.setWidth 32 b0.toBitVec &&& (128 : BitVec 32)) = 0#32 :=
                (u8_and80_iff_zext32 b0).mpr hpos80
              sym => fstep; fstep; fstep; fstep; tactic =>
                refine rsa_wpRoInd_join_group (fun _ mj => m2 = mj ∧
                  parseDerUintBytes bs = some (raw, rest))
                  (fun _ _ mj ⟨hmj, hpSome⟩ => by
                    cases hmj
                    rw [hpSome] at hMatch; dsimp only at hMatch
                    obtain ⟨v0, v1, hm2Cells⟩ := region16_to_two_cell64 (by fperm hm2 :
                      (region outPtr 16 ⋆ (Eq (cbs'.At cbsPtr) ⋆ Eq (rawCbs.At rawPtr) ⋆ R)) m2)
                    have houtEq : rawCbs =
                        ⟨cbs.data + BitVec.ofNat 64 (bs.length - rest.length - raw.length),
                          BitVec.ofNat 64 raw.length⟩ := by
                      dsimp only [rawCbs, hdr]
                      rw [show bs.length - (raw.length + rest.length) =
                        bs.length - rest.length - raw.length by omega]
                    have hcbs'Eq : cbs' =
                        ⟨cbs.data + BitVec.ofNat 64 (bs.length - rest.length),
                          BitVec.ofNat 64 rest.length⟩ := by
                      dsimp only [cbs']; congr 1
                    have hm2Cells' : (cell64 outPtr v0 ⋆ cell64 (outPtr + 8#64) v1 ⋆
                        Eq (cbs'.At cbsPtr) ⋆ Eq (rawCbs.At rawPtr) ⋆ R) m2 := by fperm hm2Cells
                    clear hm2 hm2Cells
                    sym => fsteps_nogrp; tactic =>
                      rename_i m4 hm4
                      have hfinal : ((Eq (cbs'.At cbsPtr) ⋆ Eq (rawCbs.At outPtr) ⋆ R) ⋆
                          region rawPtr 16) m4 := by
                        have h1 := cbs_At_to_region (p := rawPtr) (by fperm hm4)
                        rw [cbs_At_eq_sep (p := outPtr)]; fperm h1
                      rw [houtEq, hcbs'Eq] at hfinal
                      exact hdone (1#32, ()) m4 _ hfinal fun m' hm' => by
                        sym => fsteps_nogrp; tactic => exact hm')
                  fun Jkeep hJkeep => by
                    cases htail : tail with
                    | nil =>
                      have hlen1 : raw.length = 1 := by rw [hraw, htail]; rfl
                      have hlt2 : ¬ (2 ≤ (BitVec.ofNat 64 raw.length).toNat) := by
                        rw [hrawLenBv, hlen1]; omega
                      have hpSome : parseDerUintBytes bs = some (raw, rest) := by
                        unfold parseDerUintBytes; rw [hSome, hraw, htail]; simp [hpos80]
                      sym => fsteps_nogrp; tactic => exact ⟨rfl, hpSome⟩
                    | cons b1 restT =>
                      have hlenGe2 : 2 ≤ (BitVec.ofNat 64 raw.length).toNat := by
                        rw [hrawLenBv, hraw, htail]; simp
                      by_cases hb0z : b0 = 0x00
                      · have heq0 : BitVec.setWidth 32 b0.toBitVec = 0#32 := by rw [hb0z]; rfl
                        have hraw1Lt : 1 < raw.length := by rw [hraw, htail]; simp
                        have hldB1 : loadVal (roLoadMem ro.mem m2) i8
                            (cbs.data + BitVec.ofNat 64 hdr + 1#64) = some b1.toBitVec := by
                          have h := load_byte_of_bytesReadable hrawRead hraw1Lt hrawLt
                          simpa [hraw, htail] using h
                        sym => fsteps_nogrp; tactic =>
                          refine ⟨b1.toBitVec, by rwa [hsext1], ?_⟩
                          by_cases hb1Low : (b1 &&& 0x80) = 0
                          · have heq1 : (BitVec.setWidth 32 b1.toBitVec &&& (128 : BitVec 32)) =
                                0#32 := (u8_and80_iff_zext32 b1).mpr hb1Low
                            have hpNone : parseDerUintBytes bs = none := by
                              unfold parseDerUintBytes; rw [hSome, hraw, htail, hb0z]
                              simp [hb1Low]
                            sym => fsteps_nogrp; tactic => exact hfailUnwind hpNone
                          · have hne1 : (BitVec.setWidth 32 b1.toBitVec &&& (128 : BitVec 32)) ≠
                                0#32 := mt (u8_and80_iff_zext32 b1).mp hb1Low
                            have hpSome : parseDerUintBytes bs = some (b1 :: restT, rest) := by
                              unfold parseDerUintBytes; rw [hSome, hraw, htail, hb0z]
                              simp [hb1Low]
                            rw [hpSome] at hMatch; dsimp only at hMatch
                            obtain ⟨v0, v1, hm2Cells⟩ := region16_to_two_cell64 (by fperm hm2 :
                              (region outPtr 16 ⋆ (Eq (cbs'.At cbsPtr) ⋆
                                Eq (rawCbs.At rawPtr) ⋆ R)) m2)
                            let outD := cbs.data + BitVec.ofNat 64 hdr + 1#64
                            let outL := BitVec.ofNat 64 raw.length - (1 : BitVec 64)
                            have houtDEq : outD = cbs.data + BitVec.ofNat 64
                                (bs.length - rest.length - (b1 :: restT).length) := by
                              dsimp only [outD, hdr]
                              rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1
                                from rfl, ← BitVec.ofNat_add]
                              congr 1; congr 1
                              rw [hraw, htail] at hSum ⊢; simp only [List.length_cons] at hSum ⊢
                              omega
                            have houtLEq : outL = BitVec.ofNat 64 (b1 :: restT).length := by
                              dsimp only [outL]
                              apply BitVec.eq_of_toNat_eq
                              have hle1 : (1 : BitVec 64) ≤ BitVec.ofNat 64 raw.length := by
                                rw [BitVec.le_def, hrawLenBv]; change 1 ≤ raw.length; omega
                              have hltB1 : (b1 :: restT).length < 2 ^ 64 := by
                                rw [hraw, htail] at hrawLt; simp at hrawLt ⊢; omega
                              rw [BitVec.toNat_sub_of_le hle1, hrawLenBv,
                                show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
                                Nat.mod_eq_of_lt hltB1]
                              rw [hraw, htail]; simp
                            have hcbs'Eq : cbs' =
                                ⟨cbs.data + BitVec.ofNat 64 (bs.length - rest.length),
                                  BitVec.ofNat 64 rest.length⟩ := by
                              dsimp only [cbs']; congr 1
                            have hm2Cells' : (cell64 outPtr v0 ⋆ cell64 (outPtr + 8#64) v1 ⋆
                                Eq (cbs'.At cbsPtr) ⋆ Eq (rawCbs.At rawPtr) ⋆ R) m2 := by
                              fperm hm2Cells
                            clear hm2 hm2Cells
                            sym => fsteps_nogrp; tactic =>
                              rename_i m4 hm4
                              have hfinal : ((Eq (cbs'.At cbsPtr) ⋆
                                  Eq (({ data := outD, len := outL } : CBS).At outPtr) ⋆ R) ⋆
                                  region rawPtr 16) m4 := by
                                have h1 := cbs_At_to_region (p := rawPtr) (by fperm hm4)
                                rw [cbs_At_eq_sep (p := outPtr)]; fperm h1
                              rw [houtDEq, houtLEq, hcbs'Eq] at hfinal
                              exact hdone (1#32, ()) m4 _ hfinal fun m' hm' => by
                                sym => fsteps_nogrp; tactic => exact hm'
                      · have hne0 : BitVec.setWidth 32 b0.toBitVec ≠ 0#32 :=
                          (bv8_zext32_ne_zero _).mpr fun h => hb0z (UInt8.toBitVec_inj.mp h)
                        have hpSome : parseDerUintBytes bs = some (raw, rest) := by
                          unfold parseDerUintBytes; rw [hSome, hraw, htail]
                          simp [hpos80, hb0z]
                        sym => fsteps_nogrp; tactic => exact ⟨rfl, hpSome⟩

#assert_std3 bssl_rsa_parse_der_uint_bytes_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Rsa
