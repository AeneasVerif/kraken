/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.TlsRecord
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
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
# WP Soundness Proof for `bssl_tls_seal_record_cap`
(`Proofs.Ssl.TlsRecord.bssl_tls_seal_record_cap`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.TlsRecord
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.TlsRecord
open scoped LeanQbe.T.FC

private theorem cap_max_inner_m1 : (2 ^ 64 - BitVec.toNat (1 : BitVec 64) +
    BitVec.toNat (16385 : BitVec 64)) % 2 ^ 64 = 16384 := by decide

private theorem cap_max_inner_m1_sub (ptLen : BitVec 64) (hle : ptLen.toNat ≤ 16384) :
    (2 ^ 64 - ptLen.toNat + (2 ^ 64 - BitVec.toNat (1 : BitVec 64) +
      BitVec.toNat (16385 : BitVec 64))) % 2 ^ 64 = 16384 - ptLen.toNat := by
  have : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have : BitVec.toNat (16385 : BitVec 64) = 16385 := rfl
  omega

/-- Deterministic WP proof for `bssl_tls_seal_record_cap(actx, ctype_and_pad, pt, pt_len, out_rec,
out_len_cap)` against `bsslTlsSealRecordCapSpec ro`: enforces non-null `out_len_cap` (`-80`),
inner plaintext overflow (`-22`), and output buffer capacity (`-80`) before delegating directly to
`bssl_tls_seal_record`. -/
public theorem bssl_tls_seal_record_cap_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hSeal : Γ.Has "bssl_tls_seal_record" (bsslTlsSealRecordSpec ro)) :
    ∀ xs m Q X, bsslTlsSealRecordCapSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls_seal_record_cap_body xs m Q X := by
  rintro ⟨actxPtr, ctypeAndPad, ptPtr, ptLen, outRecPtr, outCapPtr, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wpRoInd, bssl_tls_seal_record_cap_body, bsslTlsSealRecordCapSpec] at hspec ⊢
  by_cases hnull : outCapPtr = 0#64
  · rw [ite_eq_left hnull] at hspec
    sym => fsteps_nogrp
  · rw [ite_eq_right hnull] at hspec
    rcases hspec with ⟨outCap, R_cap, hmCap, hspec⟩
    sym =>
      fsteps_nogrp
      · ftactic =>
          simp only [cap_max_inner_m1] at hc
          rw [ite_eq_left (Or.inl hc)] at hspec
          rw [neg_zext_22]; exact hspec
      · ftactic =>
          simp only [cap_max_inner_m1, bv64_sext_8_mod64] at *
          have hle : ptLen.toNat ≤ 16384 := by omega
          rw [cap_max_inner_m1_sub ptLen hle] at hc
          rw [ite_eq_left (Or.inr hc)] at hspec
          rw [neg_zext_22]; exact hspec
      · ftactic =>
          simp only [cap_max_inner_m1, bv64_sext_8_mod64] at *
          have hle : ptLen.toNat ≤ 16384 := by omega
          simp only [cap_max_inner_m1_sub ptLen hle] at *
          have hnot : ¬ (16384 < ptLen.toNat ∨
              16384 - ptLen.toNat < (ctypeAndPad >>> 8).toNat) := by omega
          have hltCap : outCap.toNat < 5 + ptLen.toNat + 1 + (ctypeAndPad >>> 8).toNat + 16 := by
            have : (5 : BitVec 64).toNat = 5 := rfl; have : (1 : BitVec 64).toNat = 1 := rfl
            have : (16 : BitVec 64).toNat = 16 := rfl; omega
          rw [ite_eq_right hnot, ite_eq_left hltCap] at hspec
          rw [neg_zext_80]; exact hspec
      · ftactic =>
          simp only [cap_max_inner_m1, bv64_sext_8_mod64] at *
          have hle : ptLen.toNat ≤ 16384 := by omega
          simp only [cap_max_inner_m1_sub ptLen hle] at *
          have hnot : ¬ (16384 < ptLen.toNat ∨
              16384 - ptLen.toNat < (ctypeAndPad >>> 8).toNat) := by omega
          have hok : ¬ (outCap.toNat < 5 + ptLen.toNat + 1 + (ctypeAndPad >>> 8).toNat + 16) := by
            have : (5 : BitVec 64).toNat = 5 := rfl; have : (1 : BitVec 64).toNat = 1 := rfl
            have : (16 : BitVec 64).toNat = 16 := rfl; omega
          rw [ite_eq_right hnot, ite_eq_right hok] at hspec
          exact FC.Head.head_wpRoInd_call_ret rfl rfl (hSeal _ m Q X hspec)

#assert_std3 bssl_tls_seal_record_cap_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord
