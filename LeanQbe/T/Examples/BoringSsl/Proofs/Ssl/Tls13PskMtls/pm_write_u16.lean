/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Basic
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
# FrameCalc V2.9 WP Proof of `pm_write_u16` (`Proofs.Ssl.Tls13PskMtls.pm_write_u16`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- Canonical WP proof for `pm_write_u16` against `pmWriteU16Spec`. -/
public theorem pm_write_u16_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, pmWriteU16Spec a m Q X → Func.wpRoInd ro Γ Ψ pm_write_u16_body a m Q X := by
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  obtain ⟨bs, hbsL, hm0⟩ := region_sep_elim hm; clear hm
  unfold Func.wpRoInd pm_write_u16_body
  sym => fsteps; tactic =>
    refine sep_eq_target (by framecalc) ?_; fold_pk
    rcases bs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> try (simp at hbsL)
    have hlo : ((v.setWidth 32 &&& 255#32).setWidth 8).toNat = v.toNat % 256 := by
      simpa [BitVec.ushiftRight_zero, Nat.pow_zero, Nat.div_one,
        bv_zext_toNat (by decide : 16 ≤ 32)] using bv_byte_shr_and (v.setWidth 32) 0 (by decide)
    simp only [toBytes1_bv8, List.cons_append, List.nil_append, List.take, List.drop,
      bv16_shr8_and_ff, hlo, pmWriteU16Bytes, Ref.encodeU16BE]

#assert_std3 pm_write_u16_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
