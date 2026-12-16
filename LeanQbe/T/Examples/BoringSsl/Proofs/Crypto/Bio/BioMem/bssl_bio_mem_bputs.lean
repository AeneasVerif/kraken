/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bio.BioMem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bio.BioMem
import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem.Basic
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
# FrameCalc WP Proof of `bssl_bio_mem_bputs`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bio.BioMem
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bio.BioMem
open scoped LeanQbe.T.FC

private theorem bv8_sext32_ne_zero : ∀ x : BitVec 8, x ≠ 0#8 → BitVec.signExtend 32 x ≠ 0#32 := by
  decide

private theorem takeWhile_ne_zero_getElem {xs : List UInt8} {i : Nat}
    (hi : i < (xs.takeWhile (· != (0 : UInt8))).length) (hiLen : i < xs.length) :
    xs[i]'hiLen ≠ (0 : UInt8) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x tl ih =>
    by_cases hx : (x != (0 : UInt8)) = true
    · simp only [List.takeWhile_cons, hx, ↓reduceIte, List.length_cons] at hi
      cases i with
      | zero => simpa using hx
      | succ k => exact ih (by omega) (by simp at hiLen; omega)
    · simp only [List.takeWhile_cons, hx, Bool.false_eq_true, ↓reduceIte, List.length_nil] at hi
      omega

/-- WP soundness proof for `bssl_bio_mem_bputs` against `bsslBioMemBputsSpec`. -/
public theorem bssl_bio_mem_bputs_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hBwrite : Γ.Has "bssl_bio_mem_bwrite" (bsslBioMemBwriteSpec ro)) :
    ∀ xs m Q X, bsslBioMemBputsSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ bssl_bio_mem_bputs_body xs m Q X := by
  rintro ⟨b, s, ⟨⟩⟩ m Q X hpre
  dsimp only [Func.wpRoInd, bssl_bio_mem_bputs_body, bsslBioMemBputsSpec] at hpre ⊢
  by_cases h0 : b = 0#64 ∨ s = 0#64
  · rw [ite_eq_left h0] at hpre; rcases h0 with rfl | rfl
    · sym => fsteps
    · by_cases hb : b = 0#64 <;> ((try subst hb); sym => fsteps)
  · rw [ite_eq_right h0] at hpre
    have hb : b ≠ 0#64 := fun h => h0 (Or.inl h)
    have hs : s ≠ 0#64 := fun h => h0 (Or.inr h)
    rcases hpre with ⟨strBs, n, hnEq, hnul, hnLe, hlen64, hbr, hbwrite⟩
    have hnLeCap : n ≤ 65536 := by omega
    sym => fsteps_nogrp; tactic =>
      refine wpRoInd_while_record_mem (α := Nat) (fun i => (BitVec.ofNat 64 i, ())) (fun i => n - i)
        (fun i ml => i ≤ n ∧ ml = m)
        (fun J hJ => hJ 0 m ⟨Nat.zero_le _, rfl⟩)
        (fun J i ml ⟨hi, hml⟩ ih => ?_)
      cases hml
      have hi64 : i < 2 ^ 64 := by omega
      have hult : (BitVec.ofNat 64 i).ult (65536 : BitVec 64) = decide (i < 65536) := by
        simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
      dsimp only [Blocks.get]
      refine wpRoInd_while_record_mem (α := Unit) (fun _ => ()) (fun _ => 0)
        (fun _ ml2 => i = n ∧ ml2 = m)
        (fun Jx hJx => ?_)
        (fun _ _ ml2 ⟨hieq, hm2⟩ _ => by
          cases hm2
          dsimp only [Blocks.get]
          rw [hieq]
          change wpRoInd ro Γ Ψ Q X
            (.call "bssl_bio_mem_bwrite" (as := [i64, i64, i32]) (bs := [i32])
              (Arg.var b, Arg.var s, Arg.var (BitVec.setWidth 32 (BitVec.ofNat 64 n)), ())
              fun rc => .ret (rs := [i32]) (Arg.var rc.1, ())) m
          rw [bv64_trunc32_ofNat (by omega : n < 2 ^ 32)]
          exact wpRoInd_call_m hBwrite
            (bsslBioMemBwriteSpec_mono hbwrite fun ⟨rc, ⟨⟩⟩ m1 hq => hq))
      by_cases hltN : i < n
      · have hiStr : i < strBs.length := by omega
        have hiCap : i < 65536 := by omega
        have hld := load_byte_of_bytesReadable hbr hlen64 hiStr hi64
        have hchNe : (strBs[i]'hiStr) ≠ (0 : UInt8) :=
          takeWhile_ne_zero_getElem (by omega) hiStr
        have hbvNe : (strBs[i]'hiStr).toBitVec ≠ 0#8 := fun hz =>
          hchNe (UInt8.eq_of_toBitVec_eq hz)
        dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
          CmpOp.evalBits, i64, i32, i8]
        rw [show (BitVec.ofNat 64 i).ult (65536 : BitVec 64) = true by
          rw [hult]; exact decide_eq_true hiCap]
        refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
        refine ⟨(strBs[i]'hiStr).toBitVec, hld, ?_⟩
        have hsextNe : BitVec.signExtend 32 (strBs[i]'hiStr).toBitVec ≠ (0 : BitVec 32) :=
          bv8_sext32_ne_zero _ hbvNe
        rw [show decide (BitVec.signExtend 32 (strBs[i]'hiStr).toBitVec ≠ (0 : BitVec 32)) = true
          from decide_eq_true hsextNe]
        refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
        rw [show BitVec.ofNat 64 i + (1 : BitVec 64) = BitVec.ofNat 64 (i + 1) from
          bv64_add_ofNat (a := i) (b := 1) (by omega)]
        exact ih (i + 1) m (by omega) ⟨by omega, rfl⟩
      · have hiEq : i = n := by omega
        by_cases hcap : n < 65536
        · have hnulN : strBs[n]? = some (0 : UInt8) := hnul hcap
          have hnStr : n < strBs.length := Classical.byContradiction fun hge => by
            rw [List.getElem?_eq_none (by omega)] at hnulN; cases hnulN
          have hget0 : strBs[n]'hnStr = (0 : UInt8) := by
            rw [List.getElem?_eq_getElem hnStr] at hnulN; exact Option.some.inj hnulN
          have hld := load_byte_of_bytesReadable hbr hlen64 hnStr (by omega)
          rw [hget0, ← hiEq] at hld
          dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
            CmpOp.evalBits, i64, i32, i8]
          rw [show (BitVec.ofNat 64 i).ult (65536 : BitVec 64) = true by
            rw [hult, hiEq]; exact decide_eq_true hcap]
          refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
          refine ⟨(0 : UInt8).toBitVec, hld, ?_⟩
          rw [show decide (BitVec.signExtend 32 (0 : UInt8).toBitVec ≠ (0 : BitVec 32)) = false by
            decide]
          exact ⟨fun hf => Bool.noConfusion hf, fun _ => hJx () m ⟨hiEq, rfl⟩⟩
        · dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
            CmpOp.evalBits, i64, i32, i8]
          rw [show (BitVec.ofNat 64 i).ult (65536 : BitVec 64) = false by
            rw [hult, hiEq]; exact decide_eq_false hcap]
          exact ⟨fun hf => Bool.noConfusion hf, fun _ => hJx () m ⟨hiEq, rfl⟩⟩

#assert_std3 bssl_bio_mem_bputs_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
