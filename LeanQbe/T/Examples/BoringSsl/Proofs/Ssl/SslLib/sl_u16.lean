/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord.Basic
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
# FrameCalc V2.9 WP Proof of `sl_u16`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslLib
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.TlsRecord
open scoped LeanQbe.T.FC

private theorem bv16_u16be_eq (b0 b1 : BitVec 8) :
    BitVec.setWidth 16
      ((BitVec.setWidth 32 (BitVec.setWidth 16 b0) <<< 8) |||
       BitVec.setWidth 32 (BitVec.setWidth 16 b1)) =
    BitVec.ofNat 16 (b0.toNat * 256 + b1.toNat) := by
  have h32 := bv32_u16be_eq b0 b1
  have h16 := congrArg (BitVec.setWidth 16) h32
  have htrunc : BitVec.setWidth 16 (BitVec.setWidth 32 (BitVec.setWidth 16
      ((BitVec.setWidth 32 (BitVec.setWidth 16 b0) <<< 8) |||
       BitVec.setWidth 32 (BitVec.setWidth 16 b1)))) =
      BitVec.setWidth 16 ((BitVec.setWidth 32 (BitVec.setWidth 16 b0) <<< 8) |||
       BitVec.setWidth 32 (BitVec.setWidth 16 b1)) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  rw [htrunc] at h16; rw [h16]
  apply BitVec.eq_of_toNat_eq
  have hb0 := b0.isLt; have hb1 := b1.isLt
  simp [BitVec.toNat_ofNat]

/-- WP soundness proof for `sl_u16` against `slU16Spec`. -/
public theorem sl_u16_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, slU16Spec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ sl_u16_body xs m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨b0, b1, hRd, hQ⟩
  dsimp only [Func.wpRoInd, sl_u16_body]
  have hld0 : loadVal (roLoadMem ro.mem m) i8 (p + BitVec.signExtend 64 (0 : BitVec 32)) =
      some b0.toBitVec := by
    rw [show BitVec.signExtend 64 (0 : BitVec 32) = BitVec.ofNat 64 0 from rfl]
    exact load_byte_off_bytesReadable (off := 0) (by simp) (by simp) hRd
  have hld1 : loadVal (roLoadMem ro.mem m) i8 (p + BitVec.signExtend 64 (1 : BitVec 32)) =
      some b1.toBitVec := by
    rw [show BitVec.signExtend 64 (1 : BitVec 32) = BitVec.ofNat 64 1 from rfl]
    exact load_byte_off_bytesReadable (off := 1) (by simp) (by simp) hRd
  sym =>
    fstep; fstep; ftactic => refine FC.Head.head_wpRoInd_load rfl hld0 ?_
    fstep; fstep; fstep; fstep; fstep
    ftactic => refine FC.Head.head_wpRoInd_load rfl hld1 ?_
    fstep; fstep; fstep; fstep; fstep
    ftactic =>
      dsimp only [vals, Arg.val, lift1, lift2, i16, i32, UInt8.toNat] at *
      rw [show (8 : BitVec 32).toNat % 32 = 8 from rfl, bv16_u16be_eq]
      exact hQ

#assert_std3 sl_u16_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslLib
