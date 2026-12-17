/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib.Basic
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.WnfSyntax
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.WnfSyntax
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `ssl_ct_is_all_zero` (CSPRNG All-Zero Guard)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref.BioSsl
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord
open scoped LeanQbe.T.FC

private theorem foldl_or_take_succ (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    (bs.take (i + 1)).foldl (fun acc b => acc ||| b) 0 =
      ((bs.take i).foldl (fun acc b => acc ||| b) 0) ||| bs[i]'hi := by
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- WP soundness proof for branchless `ssl_ct_is_all_zero` against `sslCtIsAllZeroSpec`. -/
public theorem ssl_ct_is_all_zero_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, sslCtIsAllZeroSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ ssl_ct_is_all_zero_body xs m Q X := by
  rintro ⟨bufPtr, len, ⟨⟩⟩ m Q X ⟨bs, hlen, hRd, hQ⟩
  dsimp only [Func.wpRoInd, ssl_ct_is_all_zero_body]
  have hmax : bs.length < 2 ^ 64 := hlen ▸ len.isLt
  refine aead_wpRoInd_loop1 (ts := [i32, i64])
    (fun n xs ml => m = ml ∧ xs.2.1.toNat ≤ len.toNat ∧ n = len.toNat - xs.2.1.toNat ∧
      xs.1 = BitVec.setWidth 32
        ((bs.take xs.2.1.toNat).foldl (fun a b => a ||| b) 0).toBitVec) ?_ ?_
  · rintro J n ⟨acc, i, ⟨⟩⟩ ml ih ⟨rfl, hiLe, hn, hacc⟩
    dsimp only at hiLe hn hacc
    by_cases hiLt : i.toNat < len.toNat
    · have hiBs : i.toNat < bs.length := by omega
      have hld : loadVal (roLoadMem ro.mem m) i8 (bufPtr + i) =
          some (bs[i.toNat]'hiBs).toBitVec := by
        have h := load_byte_off_bytesReadable (off := i.toNat) hiBs hmax hRd
        simpa [BitVec.ofNat_toNat] using h
      have hi1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := by wnf; omega
      sym =>
        fstep; fstep; fstep
        ftactic => refine FC.Head.head_wpRoInd_load rfl hld ?_
        fsteps_nogrp; ftactic =>
          refine ih (len.toNat - (i.toNat + 1)) _ m (by omega)
            ⟨rfl, by dsimp only; rw [hi1]; omega, by dsimp only; rw [hi1], ?_⟩
          dsimp only; rw [hi1, foldl_or_take_succ bs i.toNat hiBs, hacc, zext32_or_acc_step]
    · have hiEq : i.toNat = len.toNat := by omega
      rw [hiEq, ← hlen, List.take_of_length_le (Nat.le_refl _)] at hacc
      by_cases h0 : acc = 0#32
      · have hEq0 : bs.foldl (fun a b => a ||| b) 0 = 0 :=
          (zext32_u8_eq_zero_iff _).mp (hacc ▸ h0)
        have hiz : isAllZeroBytes bs = true := by simp [isAllZeroBytes, hEq0]
        rw [hiz] at hQ; simp only [↓reduceIte] at hQ
        sym => fsteps
      · have hNe0 : bs.foldl (fun a b => a ||| b) 0 ≠ 0 := fun hz =>
          h0 (hacc ▸ (zext32_u8_eq_zero_iff _).mpr hz)
        have hiz : isAllZeroBytes bs = false := by simp [isAllZeroBytes, beq_false_of_ne hNe0]
        rw [hiz] at hQ; simp only [Bool.false_eq_true, ↓reduceIte] at hQ
        sym => fsteps
  · intro J hJ
    sym => fsteps_nogrp; ftactic =>
      exact hJ len.toNat (0#32, 0#64, ()) m ⟨rfl, Nat.zero_le _, by simp, by simp⟩

#assert_std3 ssl_ct_is_all_zero_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
