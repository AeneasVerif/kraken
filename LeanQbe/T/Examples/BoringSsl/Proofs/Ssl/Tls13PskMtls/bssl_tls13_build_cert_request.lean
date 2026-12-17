/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
public import LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Helpers
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_tls13_build_cert_request`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Ref.Rfc8446
open LeanQbe.T.Examples.BoringSsl.Ref.PskMtls
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Both
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Both
open scoped LeanQbe.T.FC

private theorem flatMap_encodeU16BE_len (algs : List UInt16) :
    (algs.flatMap fun a => encodeU16BE a.toNat).length = algs.length * 2 := by
  induction algs with
  | nil => rfl
  | cons a rest ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp only [encodeU16BE, List.length_cons, List.length_nil]
    omega

private theorem buildCertRequestWire_eq (algs : List UInt16) :
    buildCertRequestWire algs =
      [13] ++ encodeU24BE (9 + algs.length * 2) ++ [0] ++
      encodeU16BE (6 + algs.length * 2) ++ encodeU16BE 0x000d ++
      encodeU16BE (2 + algs.length * 2) ++ encodeU16BE (algs.length * 2) ++
      algs.flatMap (fun a => encodeU16BE a.toNat) := by
  have hfl := flatMap_encodeU16BE_len algs
  simp only [buildCertRequestWire, RfcCertificateRequest.withSigAlgs,
    RfcCertificateRequest.encodeMessage, RfcCertificateRequest.toHandshakeMessage,
    RfcCertificateRequest.encodeBody, HandshakeMessage.encode, HandshakeType.toUInt8,
    tls3MtCertificateRequest, encodeExtensions, extSignatureAlgorithms,
    extTypeSignatureAlgorithms, Extension.encode, vecU8, vecU16,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    List.length_cons, List.length_nil, List.append_assoc, hfl]
  simp only [show ∀ n, (encodeU16BE n).length = 2 from fun _ => rfl]
  have h9 : 0 + 1 + (2 + (2 + (2 + (2 + algs.length * 2)))) = 9 + algs.length * 2 := by omega
  have h6 : 2 + (2 + (2 + algs.length * 2)) = 6 + algs.length * 2 := by omega
  have h0d : (13 : UInt16).toNat = 0x000d := rfl
  rw [h9, h6, h0d]; rfl

private theorem split_cr_region {p : BitVec 64} {n : Nat} (hn : n ≤ 32) :
    region p (13 + n * 2) =
      (region p 1 ⋆ region (p + 1#64) 3 ⋆ region (p + 4#64) 1 ⋆
       region (p + 5#64) 2 ⋆ region (p + 7#64) 2 ⋆ region (p + 9#64) 2 ⋆
       region (p + 11#64) 2 ⋆ region (p + 13#64) (n * 2)) := by
  have s1 := RegionBytes.region_split_eq (a := p) (n1 := 1) (n2 := 12 + n * 2) (n := 13 + n * 2)
    (by omega) (by omega)
  have s2 := RegionBytes.region_split_eq (a := p + 1#64) (n1 := 3) (n2 := 9 + n * 2)
    (n := 12 + n * 2) (by omega) (by omega)
  have s3 := RegionBytes.region_split_eq (a := p + 4#64) (n1 := 1) (n2 := 8 + n * 2)
    (n := 9 + n * 2) (by omega) (by omega)
  have s4 := RegionBytes.region_split_eq (a := p + 5#64) (n1 := 2) (n2 := 6 + n * 2)
    (n := 8 + n * 2) (by omega) (by omega)
  have s5 := RegionBytes.region_split_eq (a := p + 7#64) (n1 := 2) (n2 := 4 + n * 2)
    (n := 6 + n * 2) (by omega) (by omega)
  have s6 := RegionBytes.region_split_eq (a := p + 9#64) (n1 := 2) (n2 := 2 + n * 2)
    (n := 4 + n * 2) (by omega) (by omega)
  have s7 := RegionBytes.region_split_eq (a := p + 11#64) (n1 := 2) (n2 := n * 2)
    (n := 2 + n * 2) (by omega) (by omega)
  rw [s1, s2, BitVec.add_assoc, show (1#64 : BitVec 64) + 3#64 = 4#64 from rfl,
    s3, BitVec.add_assoc, show (4#64 : BitVec 64) + 1#64 = 5#64 from rfl,
    s4, BitVec.add_assoc, show (5#64 : BitVec 64) + 2#64 = 7#64 from rfl,
    s5, BitVec.add_assoc, show (7#64 : BitVec 64) + 2#64 = 9#64 from rfl,
    s6, BitVec.add_assoc, show (9#64 : BitVec 64) + 2#64 = 11#64 from rfl,
    s7, BitVec.add_assoc, show (11#64 : BitVec 64) + 2#64 = 13#64 from rfl]
  funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem merge_cr_wire {p : BitVec 64} {algs : List UInt16} {F : Mem 64 → Prop} {m : Mem 64}
    (hn : algs.length ≤ 32)
    (hm : (cell (t := i8) p 13#8 ⋆
      Eq ((encodeU24BE (9 + algs.length * 2)).At (p + 1#64)) ⋆
      cell (t := i8) (p + 4#64) 0#8 ⋆
      Eq ((encodeU16BE (6 + algs.length * 2)).At (p + 5#64)) ⋆
      Eq ((encodeU16BE 0x000d).At (p + 7#64)) ⋆
      Eq ((encodeU16BE (2 + algs.length * 2)).At (p + 9#64)) ⋆
      Eq ((encodeU16BE (algs.length * 2)).At (p + 11#64)) ⋆
      Eq ((algs.flatMap fun a => encodeU16BE a.toNat).At (p + 13#64)) ⋆ F) m) :
    (Eq ((buildCertRequestWire algs).At p) ⋆ F) m := by
  rw [buildCertRequestWire_eq]
  have hfl := flatMap_encodeU16BE_len algs
  have hAt : Eq ((([13] : List UInt8) ++ encodeU24BE (9 + algs.length * 2) ++ [0] ++
      encodeU16BE (6 + algs.length * 2) ++ encodeU16BE 0x000d ++
      encodeU16BE (2 + algs.length * 2) ++ encodeU16BE (algs.length * 2) ++
      algs.flatMap (fun a : UInt16 => encodeU16BE a.toNat)).At p) =
      (cell (t := i8) p 13#8 ⋆
       Eq ((encodeU24BE (9 + algs.length * 2)).At (p + 1#64)) ⋆
       cell (t := i8) (p + 4#64) 0#8 ⋆
       Eq ((encodeU16BE (6 + algs.length * 2)).At (p + 5#64)) ⋆
       Eq ((encodeU16BE 0x000d).At (p + 7#64)) ⋆
       Eq ((encodeU16BE (2 + algs.length * 2)).At (p + 9#64)) ⋆
       Eq ((encodeU16BE (algs.length * 2)).At (p + 11#64)) ⋆
       Eq ((algs.flatMap fun a => encodeU16BE a.toNat).At (p + 13#64))) := by
    have ha : ([13] : List UInt8) ++ encodeU24BE (9 + algs.length * 2) ++ [0] ++
        encodeU16BE (6 + algs.length * 2) ++ encodeU16BE 0x000d ++
        encodeU16BE (2 + algs.length * 2) ++ encodeU16BE (algs.length * 2) ++
        algs.flatMap (fun a : UInt16 => encodeU16BE a.toNat) =
        ([13] : List UInt8) ++ (encodeU24BE (9 + algs.length * 2) ++ ([0] ++
          (encodeU16BE (6 + algs.length * 2) ++ (encodeU16BE 0x000d ++
            (encodeU16BE (2 + algs.length * 2) ++ (encodeU16BE (algs.length * 2) ++
              algs.flatMap (fun a : UInt16 => encodeU16BE a.toNat))))))) := by
      simp [List.append_assoc]
    have hl24 : ∀ k, (encodeU24BE k).length = 3 := fun _ => rfl
    have hl16 : ∀ k, (encodeU16BE k).length = 2 := fun _ => rfl
    rw [ha,
      Mem.At_append_sep _ _ p (by simp [hl24, hl16, hfl]; omega),
      show BitVec.ofNat 64 [(13 : UInt8)].length = 1#64 from rfl,
      Mem.At_append_sep _ _ (p + 1#64) (by simp [hl24, hl16, hfl]; omega),
      hl24, BitVec.add_assoc, show (1#64 : BitVec 64) + 3#64 = 4#64 from rfl,
      Mem.At_append_sep _ _ (p + 4#64) (by simp [hl16, hfl]; omega),
      show BitVec.ofNat 64 [(0 : UInt8)].length = 1#64 from rfl,
      BitVec.add_assoc, show (4#64 : BitVec 64) + 1#64 = 5#64 from rfl,
      Mem.At_append_sep _ _ (p + 5#64) (by simp [hl16, hfl]; omega),
      hl16, BitVec.add_assoc, show (5#64 : BitVec 64) + 2#64 = 7#64 from rfl,
      Mem.At_append_sep _ _ (p + 7#64) (by simp [hl16, hfl]; omega),
      hl16, BitVec.add_assoc, show (7#64 : BitVec 64) + 2#64 = 9#64 from rfl,
      Mem.At_append_sep _ _ (p + 9#64) (by simp [hl16, hfl]; omega),
      hl16, BitVec.add_assoc, show (9#64 : BitVec 64) + 2#64 = 11#64 from rfl,
      Mem.At_append_sep _ _ (p + 11#64) (by simp [hl16, hfl]; omega),
      hl16, BitVec.add_assoc, show (11#64 : BitVec 64) + 2#64 = 13#64 from rfl,
      ← cell8_eq_At_singleton p 13, ← cell8_eq_At_singleton (p + 4#64) 0]
    funext mx; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [hAt]; fperm hm

private theorem loadVal_array_i16_mem {p : BitVec 64} {xs : List (BitVec 16)} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length) (hmax : xs.length * 2 < 2 ^ 64)
    (hm : (array (t := i16) p xs ⋆ R) m) :
    loadVal m i16 (p + BitVec.ofNat 64 (i * 2)) = some (xs[i]'hi) := by
  induction xs generalizing p i R m with
  | nil => simp at hi
  | cons hd tl ih =>
    dsimp only [array] at hm
    cases i with
    | zero =>
      simp only [Nat.zero_mul, BitVec.add_zero, List.getElem_cons_zero]
      have h1 : (cell (t := i16) p hd ⋆ (array (t := i16) (p + 2#64) tl ⋆ R)) m := by fperm hm
      have hcell16 : cell (t := i16) p hd =
          Eq ((Int.toBytes (Ty.bits 16).bytes hd.toInt).At p) := by
        funext mx; dsimp only [cell, bytes, toBits]
        have h16 : (BitVec.setWidth (8 * i16.bytes) hd).toInt = hd.toInt := by
          change (BitVec.setWidth 16 hd).toInt = hd.toInt; rw [BitVec.setWidth_eq]
        rw [h16]
      rw [hcell16] at h1
      have hld := loadVal_toBytes_bits (n := 16) (a := p) (x := hd.toInt) (by decide) h1
      simpa using hld
    | succ j =>
      have hj : j < tl.length := by simp at hi; omega
      have h1 : (array (t := i16) (p + 2#64) tl ⋆ (cell (t := i16) p hd ⋆ R)) m := by fperm hm
      have hrec := ih (p := p + 2#64) (i := j) hj (by simp at hmax; omega) h1
      have ha : p + BitVec.ofNat 64 ((j + 1) * 2) = p + 2#64 + BitVec.ofNat 64 (j * 2) := by
        rw [BitVec.add_assoc]; congr 1
        rw [show (j + 1) * 2 = 2 + j * 2 by omega]
        exact (bv64_add_ofNat (a := 2) (b := j * 2) (by simp at hmax; omega)).symm
      rw [ha]; simpa using hrec

private theorem loadVal_array_i16_ro {ro : RoState} {p : BitVec 64} {xs : List (BitVec 16)}
    {i : Nat} {R_a : Mem 64 → Prop} {m : Mem 64}
    (hi : i < xs.length) (hmax : xs.length * 2 < 2 ^ 64)
    (hdisj : m.inter ro.mem = ∅) (hro : (array (t := i16) p xs ⋆ R_a) ro.mem) :
    loadVal (roLoadMem ro.mem m) i16 (p + BitVec.ofNat 64 (i * 2)) = some (xs[i]'hi) := by
  have h1 := loadVal_array_i16_mem hi hmax hro
  exact loadVal_roLoadMem_of_ro hdisj h1

set_option maxHeartbeats 500000 in
/-- WP soundness proof for `bssl_tls13_build_cert_request`. -/
public theorem bssl_tls13_build_cert_request_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hW16 : Γ.Has "pm_write_u16" pmWriteU16Spec)
    (hW24 : Γ.Has "pm_write_u24" pmWriteU24Spec) :
    ∀ a m Q X, bsslTls13BuildCertRequestSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_build_cert_request_body a m Q X := by
  rintro ⟨algsPtr, numAlgs, outPtr, outLenPtr, outCap, ⟨⟩⟩ m Q X hPre
  dsimp only [bsslTls13BuildCertRequestSpec, withZeroOutLen] at hPre
  unfold Func.wpRoInd bssl_tls13_build_cert_request_body
  by_cases hol : outLenPtr = 0#64
  · rw [ite_eq_left hol] at hPre; subst hol
    rw [ite_eq_left (Or.inr (Or.inr (Or.inl rfl)))] at hPre
    by_cases ha : algsPtr = 0#64 <;> (try subst ha) <;>
    by_cases ho : outPtr = 0#64 <;> (try subst ho) <;> sym => fsteps
  · rw [ite_eq_right hol] at hPre
    rcases hPre with ⟨R_l, hm_l, hK⟩
    obtain ⟨oldL, hmCell⟩ := region_to_cell_bits (w := 64) rfl rfl hm_l
    clear hm_l
    sym =>
      fstep; fstep; fstep; fstep; fstep; ftactic =>
        rename_i m0_st hm0_st
        apply hJ
        have hPost := hK m0_st hm0_st
        by_cases hbad : algsPtr = 0#64 ∨ outPtr = 0#64 ∨ outLenPtr = 0#64 ∨
            numAlgs = 0#64 ∨ 32 < numAlgs.toNat
        · rw [ite_eq_left hbad] at hPost
          rcases hbad with rfl | rfl | hbad | rfl | hgt
          · sym => fsteps
          · by_cases ha : algsPtr = 0#64 <;> (try subst ha) <;> sym => fsteps
          · exact absurd hbad hol
          · by_cases ha : algsPtr = 0#64 <;> (try subst ha) <;>
            by_cases ho : outPtr = 0#64 <;> (try subst ho) <;> sym => fsteps
          · have hgtB : BitVec.ult 32#64 numAlgs = true := by
              rw [BitVec.ult, show (32#64 : BitVec 64).toNat = 32 from rfl]
              exact decide_eq_true hgt
            have hnz : numAlgs ≠ 0#64 := fun h => by rw [h] at hgt; simp at hgt
            by_cases ha : algsPtr = 0#64 <;> (try subst ha) <;>
            by_cases ho : outPtr = 0#64 <;> (try subst ho) <;>
              sym => fsteps_nogrp; all_goals tactic =>
                first | exact hPost | exact absurd ‹_› hnz | omega
        · rw [ite_eq_right hbad] at hPost
          rcases not_or.mp hbad with ⟨halgsNz, hr1⟩
          rcases not_or.mp hr1 with ⟨houtNz, hr2⟩
          rcases not_or.mp hr2 with ⟨_, hr3⟩
          rcases not_or.mp hr3 with ⟨hnumNz, hle32⟩
          have hnumLe : numAlgs.toNat ≤ 32 := by omega
          have hsext1 : (BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64 = 1 := by decide
          have hshl : (numAlgs <<< 1).toNat = numAlgs.toNat * 2 := by
            rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
          have hsigExt : ((2 : BitVec 64) + (numAlgs <<< 1)).toNat = 2 + numAlgs.toNat * 2 := by
            rw [BitVec.toNat_add, hshl, show (2 : BitVec 64).toNat = 2 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hextsTo : ((4 : BitVec 64) + ((2 : BitVec 64) + (numAlgs <<< 1))).toNat =
              6 + numAlgs.toNat * 2 := by
            rw [BitVec.toNat_add, hsigExt, show (4 : BitVec 64).toNat = 4 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega
          have hbodyTo : ((1 : BitVec 64) + (2 : BitVec 64) +
              ((4 : BitVec 64) + ((2 : BitVec 64) + (numAlgs <<< 1)))).toNat =
              9 + numAlgs.toNat * 2 := by
            rw [BitVec.toNat_add, hextsTo,
              show ((1 : BitVec 64) + (2 : BitVec 64)).toNat = 3 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega
          have htotTo : ((4 : BitVec 64) + ((1 : BitVec 64) + (2 : BitVec 64) +
              ((4 : BitVec 64) + ((2 : BitVec 64) + (numAlgs <<< 1))))).toNat =
              13 + numAlgs.toNat * 2 := by
            rw [BitVec.toNat_add, hbodyTo, show (4 : BitVec 64).toNat = 4 from rfl,
              Nat.mod_eq_of_lt (by omega)]; omega
          by_cases hcap : outCap.toNat < 13 + numAlgs.toNat * 2
          · rw [ite_eq_left hcap] at hPost
            sym =>
              fsteps_nogrp
              all_goals tactic =>
                first
                | exact hPost
                | exact absurd ‹_› halgsNz
                | exact absurd ‹_› houtNz
                | exact absurd ‹_› hol
                | exact absurd ‹_› hnumNz
                | (exfalso; simp only [hsext1, hshl, hsigExt, hextsTo, hbodyTo, htotTo,
                    show (32 : BitVec 64).toNat = 32 from rfl,
                    show (4 : BitVec 64).toNat = 4 from rfl,
                    show (1 : BitVec 64).toNat = 1 from rfl,
                    show (2 : BitVec 64).toNat = 2 from rfl] at *; omega)
          · rw [ite_eq_right hcap] at hPost
            rcases hPost with ⟨algs, R, halgsL, hm0R, hAlgsRd, hQ⟩
            obtain ⟨m_rest0, hm_eq0, hrest0⟩ := sep_eq_rem_intro
              (by fperm hm0R : (region outPtr (13 + numAlgs.toNat * 2) ⋆
                (cell64 outLenPtr 0#64 ⋆ R)) m0_st)
            rw [split_cr_region hnumLe] at hm_eq0
            obtain ⟨b0, hm0c⟩ := region_to_cell_bits (w := 8) rfl rfl
              (by fperm hm_eq0 : (region outPtr 1 ⋆ _) m0_st)
            obtain ⟨b4, hm4c⟩ := region_to_cell_bits (w := 8) rfl rfl
              (by fperm hm0c : (region (outPtr + 4#64) 1 ⋆ _) m0_st)
            clear hm0c
            sym =>
              fsteps_nogrp
              all_goals (try (tactic =>
                first
                | exact absurd ‹_› halgsNz
                | exact absurd ‹_› houtNz
                | exact absurd ‹_› hol
                | exact absurd ‹_› hnumNz
                | (exfalso; simp only [hsext1, hshl, hsigExt, hextsTo, hbodyTo, htotTo,
                    show (32 : BitVec 64).toNat = 32 from rfl,
                    show (4 : BitVec 64).toNat = 4 from rfl,
                    show (1 : BitVec 64).toNat = 1 from rfl,
                    show (2 : BitVec 64).toNat = 2 from rfl] at *; omega)))
              ftactic =>
                rename_i hm_b0
                -- 1. pm_write_u24(out + 1, body_len)
                refine FC.Head.head_wpRoInd_call rfl (hW24 _ _ _ _ ?_)
                dsimp only [pmWriteU24Spec, vals, Arg.val]
                refine ⟨_, by fperm hm_b0, fun m1 hm1 => ?_⟩
                -- 2. out[4] = 0; pm_write_u16(out + 5, exts_len)
                sym => fsteps_nogrp; ftactic =>
                  rename_i hm_b4
                  refine FC.Head.head_wpRoInd_call rfl (hW16 _ _ _ _ ?_)
                  dsimp only [pmWriteU16Spec, vals, Arg.val]
                  refine ⟨_, by fperm hm_b4, fun m2 hm2 => ?_⟩
                  -- 3. pm_write_u16(out + 7, 0x000d)
                  sym => fsteps_nogrp; ftactic =>
                    refine FC.Head.head_wpRoInd_call rfl (hW16 _ _ _ _ ?_)
                    dsimp only [pmWriteU16Spec, vals, Arg.val]
                    refine ⟨_, by fperm hm2, fun m3 hm3 => ?_⟩
                    -- 4. pm_write_u16(out + 9, sig_ext_len)
                    sym => fsteps_nogrp; ftactic =>
                      refine FC.Head.head_wpRoInd_call rfl (hW16 _ _ _ _ ?_)
                      dsimp only [pmWriteU16Spec, vals, Arg.val]
                      refine ⟨_, by fperm hm3, fun m4 hm4 => ?_⟩
                      -- 5. pm_write_u16(out + 11, sig_bytes)
                      sym => fsteps_nogrp; ftactic =>
                        refine FC.Head.head_wpRoInd_call rfl (hW16 _ _ _ _ ?_)
                        dsimp only [pmWriteU16Spec, vals, Arg.val]
                        refine ⟨_, by fperm hm4, fun m5 hm5 => ?_⟩
                        -- Normalize header bytes in `hm5`
                        rw [hsext1] at hm5
                        have hbEq : pmWriteU24Bytes ((1 : BitVec 64) + (2 : BitVec 64) +
                            ((4 : BitVec 64) + ((2 : BitVec 64) + (numAlgs <<< 1)))) =
                            encodeU24BE (9 + algs.length * 2) := by
                          dsimp only [pmWriteU24Bytes]; rw [hbodyTo, halgsL]
                        have heEq : pmWriteU16Bytes (BitVec.setWidth 16 ((4 : BitVec 64) +
                            ((2 : BitVec 64) + (numAlgs <<< 1)))) =
                            encodeU16BE (6 + algs.length * 2) := by
                          dsimp only [pmWriteU16Bytes]
                          rw [BitVec.toNat_setWidth, hextsTo, halgsL,
                            Nat.mod_eq_of_lt (by omega)]
                        have hseEq : pmWriteU16Bytes (BitVec.setWidth 16 ((2 : BitVec 64) +
                            (numAlgs <<< 1))) = encodeU16BE (2 + algs.length * 2) := by
                          dsimp only [pmWriteU16Bytes]
                          rw [BitVec.toNat_setWidth, hsigExt, halgsL,
                            Nat.mod_eq_of_lt (by omega)]
                        have hsbEq : pmWriteU16Bytes (BitVec.setWidth 16 (numAlgs <<< 1)) =
                            encodeU16BE (algs.length * 2) := by
                          dsimp only [pmWriteU16Bytes]
                          rw [BitVec.toNat_setWidth, hshl, halgsL,
                            Nat.mod_eq_of_lt (by omega)]
                        have h0dEq : pmWriteU16Bytes (BitVec.setWidth 16 (13 : BitVec 32)) =
                            encodeU16BE 0x000d := rfl
                        rw [hbEq, heEq, hseEq, hsbEq, h0dEq] at hm5
                        let Hdr : Mem 64 → Prop :=
                          cell (t := i8) outPtr 13#8 ⋆
                          Eq ((encodeU24BE (9 + algs.length * 2)).At (outPtr + 1#64)) ⋆
                          cell (t := i8) (outPtr + 4#64) 0#8 ⋆
                          Eq ((encodeU16BE (6 + algs.length * 2)).At (outPtr + 5#64)) ⋆
                          Eq ((encodeU16BE 0x000d).At (outPtr + 7#64)) ⋆
                          Eq ((encodeU16BE (2 + algs.length * 2)).At (outPtr + 9#64)) ⋆
                          Eq ((encodeU16BE (algs.length * 2)).At (outPtr + 11#64))
                        have htotEq : 4#64 + (3#64 + (4#64 + (2#64 + (numAlgs <<< 1)))) =
                            BitVec.ofNat 64 (13 + numAlgs.toNat * 2) := by
                          apply BitVec.eq_of_toNat_eq
                          simp only [BitVec.toNat_add, hshl, BitVec.toNat_ofNat]
                          omega
                        -- Helper: load `algs[i]` from `mL` using the loop frame invariant
                        have hloadAlg : ∀ (i : Nat) (hi : i < algs.length) (mL : Mem 64),
                            (Hdr ⋆ Eq (((algs.take i).flatMap fun a => encodeU16BE a.toNat).At
                              (outPtr + 13#64)) ⋆
                              region (outPtr + 13#64 + BitVec.ofNat 64 (i * 2))
                                ((algs.length - i) * 2) ⋆ Eq m_rest0) mL →
                            loadVal (roLoadMem ro.mem mL) i16
                              (algsPtr + BitVec.ofNat 64 (i * 2)) = some (algs[i]'hi).toBitVec := by
                          intro i hi mL hmL
                          rcases hAlgsRd with hram | ⟨hdi, R_a, hroA⟩
                          · have h1 : (Eq m_rest0 ⋆ (fun _ => True)) mL :=
                              sep_mono_r (fun _ _ => trivial)
                                (by fperm hmL :
                                  (Eq m_rest0 ⋆
                                    (Hdr ⋆ Eq (((algs.take i).flatMap fun a =>
                                      encodeU16BE a.toNat).At (outPtr + 13#64)) ⋆
                                      region (outPtr + 13#64 + BitVec.ofNat 64 (i * 2))
                                        ((algs.length - i) * 2))) mL)
                            rcases sep_iff.mp h1 with ⟨_, mo, hu, hd, rfl, _⟩
                            have h2 : (R ⋆ cell64 outLenPtr 0#64) m_rest0 := by fperm hrest0
                            rcases sep_iff.mp h2 with ⟨mR, mC, huR, hdR, hRm, _⟩
                            obtain ⟨R_a, hRa⟩ := hram mR hRm
                            have h3 : ((array (t := i16) algsPtr (algs.map (·.toBitVec)) ⋆ R_a) ⋆
                                Eq mC) m_rest0 := sep_iff.mpr ⟨mR, mC, huR, hdR, hRa, rfl⟩
                            have h4 : (((array (t := i16) algsPtr (algs.map (·.toBitVec)) ⋆ R_a) ⋆
                                Eq mC) ⋆ Eq mo) mL := sep_iff.mpr ⟨m_rest0, mo, hu, hd, h3, rfl⟩
                            have hld := loadVal_array_i16_mem (xs := algs.map (·.toBitVec))
                              (i := i) (by simp [hi]) (by simp; omega) (by fperm h4)
                            have hld' := loadVal_roLoadMem_of_mem (ro := ro.mem) hld
                            simpa [List.getElem_map] using hld'
                          · have hro_out := region_inter_ro_of_mem_disj hdi
                              (by fperm hm0R : (region outPtr (13 + numAlgs.toNat * 2) ⋆ _) m0_st)
                            have hm_eq0' : (region outPtr (13 + numAlgs.toNat * 2) ⋆ Eq m_rest0)
                                m0_st := by rw [split_cr_region hnumLe]; fperm hm_eq0
                            rcases sep_iff.mp hm_eq0' with ⟨_, _, hu0, _, _, rfl⟩
                            have hro_rest : m_rest0.inter ro.mem = ∅ :=
                              Tls13Enc.mem_inter_empty_iff.mpr fun k hk =>
                                Tls13Enc.mem_inter_empty_iff.mp hdi k
                                  (hu0 ▸ mem_union_iff.mpr (Or.inr hk))
                            have hmL_reg : (region outPtr (13 + numAlgs.toNat * 2) ⋆
                                Eq m_rest0) mL := by
                              rw [split_cr_region hnumLe]
                              dsimp only [Hdr] at hmL
                              have c0 := cell8_to_region_sep
                                (by fperm hmL : (cell (t := i8) outPtr 13#8 ⋆ _) mL)
                              have c1 := bytes_At_to_region (n := 3) rfl
                                (by fperm c0 :
                                  (Eq ((encodeU24BE (9 + algs.length * 2)).At (outPtr + 1#64)) ⋆
                                    _) mL)
                              have c4 := cell8_to_region_sep
                                (by fperm c1 : (cell (t := i8) (outPtr + 4#64) 0#8 ⋆ _) mL)
                              have c5 := bytes_At_to_region (n := 2) rfl
                                (by fperm c4 :
                                  (Eq ((encodeU16BE (6 + algs.length * 2)).At (outPtr + 5#64)) ⋆
                                    _) mL)
                              have c7 := bytes_At_to_region (n := 2) rfl
                                (by fperm c5 :
                                  (Eq ((encodeU16BE 0x000d).At (outPtr + 7#64)) ⋆ _) mL)
                              have c9 := bytes_At_to_region (n := 2) rfl
                                (by fperm c7 :
                                  (Eq ((encodeU16BE (2 + algs.length * 2)).At (outPtr + 9#64)) ⋆
                                    _) mL)
                              have c11 := bytes_At_to_region (n := 2) rfl
                                (by fperm c9 :
                                  (Eq ((encodeU16BE (algs.length * 2)).At (outPtr + 11#64)) ⋆
                                    _) mL)
                              have c13 := bytes_At_to_region
                                (n := i * 2)
                                (by rw [flatMap_encodeU16BE_len, List.length_take_of_le (by omega)])
                                (by fperm c11 :
                                  (Eq (((algs.take i).flatMap fun a => encodeU16BE a.toNat).At
                                    (outPtr + 13#64)) ⋆ _) mL)
                              have hsp13 : region (outPtr + 13#64) (numAlgs.toNat * 2) =
                                  (region (outPtr + 13#64) (i * 2) ⋆
                                    region (outPtr + 13#64 + BitVec.ofNat 64 (i * 2))
                                      ((algs.length - i) * 2)) :=
                                RegionBytes.region_split_eq (by omega) (by omega)
                              rw [hsp13]; fperm c13
                            have hdisjL := inter_ro_empty_of_sep hro_rest
                              (by fperm hmL_reg) hro_out
                            have hld := loadVal_array_i16_ro (xs := algs.map (·.toBitVec))
                              (i := i) (by simp [hi]) (by simp; omega) hdisjL hroA
                            simpa [List.getElem_map] using hld
                        -- Loop over `i = 0 .. numAlgs`
                        let Inv : Tup Val [i64] → Mem 64 → Prop := fun (iBv, ()) mL =>
                          iBv.toNat ≤ algs.length ∧
                          (Hdr ⋆ Eq (((algs.take iBv.toNat).flatMap fun a =>
                              encodeU16BE a.toNat).At (outPtr + 13#64)) ⋆
                            region (outPtr + 13#64 + BitVec.ofNat 64 (iBv.toNat * 2))
                              ((algs.length - iBv.toNat) * 2) ⋆ Eq m_rest0) mL
                        refine wpRoInd_loop_inv Inv (fun (iBv, ()) _ => algs.length - iBv.toNat)
                          (fun J hJ => ?_) (fun J (iBv, ()) mL hInv hIH => ?_)
                        · sym => fsteps_nogrp; tactic =>
                            refine ⟨by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega, ?_⟩
                            have h0 : (0 : BitVec 64).toNat = 0 := rfl
                            simp only [h0, List.take_zero, List.flatMap_nil, Nat.zero_mul,
                              Nat.sub_zero, BitVec.add_zero, eq_nil_At_eq_emp, halgsL]
                            dsimp only [Hdr]; fperm hm5
                        · rcases hInv with ⟨hiLe, hmL⟩
                          dsimp only [Blocks.get_here]
                          by_cases hilt : iBv.toNat < algs.length
                          · have hld := hloadAlg iBv.toNat hilt mL hmL
                            have hi2 : iBv * (2 : BitVec 64) = BitVec.ofNat 64 (iBv.toNat * 2) := by
                              apply BitVec.eq_of_toNat_eq
                              simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
                                show (2 : BitVec 64).toNat = 2 from rfl]
                            have hishl :
                                iBv <<< ((BitVec.signExtend 64 (1 : BitVec 32)).toNat % 64) =
                                BitVec.ofNat 64 (iBv.toNat * 2) := by
                              rw [hsext1]
                              apply BitVec.eq_of_toNat_eq
                              simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
                                BitVec.toNat_ofNat]
                            have hspStep : region (outPtr + 13#64 + BitVec.ofNat 64 (iBv.toNat * 2))
                                ((algs.length - iBv.toNat) * 2) =
                                (region (outPtr + 13#64 + BitVec.ofNat 64 (iBv.toNat * 2)) 2 ⋆
                                  region (outPtr + 13#64 + BitVec.ofNat 64 ((iBv.toNat + 1) * 2))
                                    ((algs.length - (iBv.toNat + 1)) * 2)) := by
                              have s := RegionBytes.region_split_eq
                                (a := outPtr + 13#64 + BitVec.ofNat 64 (iBv.toNat * 2))
                                (n1 := 2) (n2 := (algs.length - (iBv.toNat + 1)) * 2)
                                (n := (algs.length - iBv.toNat) * 2) (by omega) (by omega)
                              have ha : outPtr + 13#64 + BitVec.ofNat 64 (iBv.toNat * 2) + 2#64 =
                                  outPtr + 13#64 + BitVec.ofNat 64 ((iBv.toNat + 1) * 2) := by
                                rw [BitVec.add_assoc]; congr 1
                                rw [show (iBv.toNat + 1) * 2 = iBv.toNat * 2 + 2 by omega]
                                exact bv64_add_ofNat (a := iBv.toNat * 2) (b := 2) (by omega)
                              rw [s, ha]
                            rw [hspStep] at hmL
                            sym =>
                              fsteps_nogrp
                              all_goals (try (tactic => exfalso; omega))
                              ftactic =>
                                refine FC.Head.head_wpRoInd_load rfl (by rwa [hi2]) ?_
                                refine FC.Head.head_wpRoInd_call rfl (hW16 _ _ _ _ ?_)
                                dsimp only [pmWriteU16Spec, vals, Arg.val]
                                rw [hishl]
                                refine ⟨_, by fperm hmL, fun mL' hmL' => ?_⟩
                                have hiInc : (iBv + (1 : BitVec 64)).toNat = iBv.toNat + 1 := by
                                  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                                    Nat.mod_eq_of_lt (by omega)]
                                sym =>
                                  fsteps_nogrp
                                  · tactic => rw [hiInc]; omega
                                  · tactic =>
                                      refine ⟨by rw [hiInc]; omega, ?_⟩
                                      rw [hiInc, List.take_succ_eq_append_getElem hilt,
                                        List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                                        List.append_nil,
                                        Mem.At_append_sep _ _ (outPtr + 13#64)
                                          (by rw [flatMap_encodeU16BE_len,
                                                List.length_take_of_le (by omega)]
                                              simp only [encodeU16BE, List.length_cons,
                                                List.length_nil]; omega),
                                        flatMap_encodeU16BE_len,
                                        List.length_take_of_le (by omega)]
                                      dsimp only [pmWriteU16Bytes] at hmL'
                                      fperm hmL'
                          · have hiEq : iBv.toNat = algs.length := by omega
                            rw [hiEq, List.take_length, Nat.sub_self, Nat.zero_mul,
                              region_zero_eq_emp] at hmL
                            have hmL_full := sep_eq_rem_elim
                              (by fperm hmL : (_ ⋆ Eq m_rest0) mL) hrest0
                            sym =>
                              fsteps
                              all_goals tactic =>
                                first
                                | omega
                                | (rename_i hm_end
                                   rw [htotEq] at hm_end
                                   dsimp only [Hdr] at hm_end
                                   have hmg := merge_cr_wire (p := outPtr) (algs := algs)
                                     (F := cell64 outLenPtr
                                       (BitVec.ofNat 64 (13 + numAlgs.toNat * 2)) ⋆ R)
                                     (by omega) (by fperm hm_end)
                                   fperm hmg)

#assert_std3 bssl_tls13_build_cert_request_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
