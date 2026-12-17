/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Basic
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
# FrameCalc V2.9 WP Proof of `pm_read_u16` (`Proofs.Ssl.Tls13PskMtls.pm_read_u16`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

open LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

private theorem pmReadU16_bv_eq (b0 b1 : BitVec 8) :
    BitVec.setWidth 16 (BitVec.setWidth 32 (BitVec.setWidth 16 b0) <<< 8 |||
      BitVec.setWidth 32 (BitVec.setWidth 16 b1)) =
    BitVec.setWidth 16 b0 <<< 8 ||| BitVec.setWidth 16 b1 := by
  apply BitVec.eq_of_toNat_eq
  have h0 : b0.toNat < 256 := b0.isLt
  have h1 : b1.toNat < 256 := b1.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 16),
    Nat.mod_eq_of_lt (by omega : b1.toNat < 2 ^ 16),
    Nat.mod_eq_of_lt (by omega : b0.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b1.toNat < 2 ^ 32),
    Nat.shiftLeft_eq]
  have hlt1 : b0.toNat * 2 ^ 8 < 2 ^ 16 := by omega
  have hlt2 : b0.toNat * 2 ^ 8 < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt]
  exact Nat.or_lt_two_pow (by omega) (by omega)

/-- `pm_read_u16(p)` decodes 2 big-endian bytes from RAM or `.rodata`. -/
public theorem pm_read_u16_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, pmReadU16Spec ro a m Q X → Func.wpRoInd ro Γ Ψ pm_read_u16_body a m Q X := by
  rintro ⟨p, ⟨⟩⟩ m Q X ⟨b0, b1, hbr, hQ⟩
  have hl0 := load_byte_of_bytesReadable hbr (off := 0) (by simp) (by simp)
  have hl1 := load_byte_of_bytesReadable hbr (off := 1) (by simp) (by simp)
  rw [show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero] at hl0
  unfold Func.wpRoInd pm_read_u16_body
  sym =>
    fsteps; ftactic =>
      refine FC.Head.head_wpRoInd_load rfl
        (by simpa [bv64_signExtend_zero, BitVec.add_zero] using hl0) ?_
      sym =>
        fsteps; ftactic =>
          refine FC.Head.head_wpRoInd_load rfl (by simpa [bv64_signExtend_one] using hl1) ?_
          sym => fsteps; tactic =>
            simpa [pmReadU16Bv, pmReadU16_bv_eq] using hQ

#assert_std3 pm_read_u16_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
