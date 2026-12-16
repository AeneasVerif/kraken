/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient.Basic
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
# WP Soundness Proof for `cw_write_u24_be` (`Proofs.Ssl.HandshakeClient.cw_write_u24_be`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Src.Ssl.HandshakeClient
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- Canonical WP proof for `cw_write_u24_be` against `cwWriteU24BeSpec`. -/
public theorem cw_write_u24_be_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, cwWriteU24BeSpec a m Q X → Func.wpRoInd ro Γ Ψ cw_write_u24_be_body a m Q X := by
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  obtain ⟨bs, hbsL, hm0⟩ := region_sep_elim hm; clear hm
  unfold Func.wpRoInd cw_write_u24_be_body
  sym => fsteps; tactic =>
    refine sep_eq_target (by framecalc) ?_; fold_pk
    have h3 := write_3_eq bs 0 (((v >>> 16) &&& 255#64).setWidth 8)
      (((v >>> 8) &&& 255#64).setWidth 8) ((v &&& 255#64).setWidth 8) (by omega)
    simp only [List.take_zero, List.nil_append, Nat.zero_add,
      List.drop_eq_nil_of_le (by omega : bs.length ≤ 3), List.append_nil] at h3
    have hlo : ((v &&& 255#64).setWidth 8).toNat = v.toNat % 256 := by
      simpa [BitVec.ushiftRight_zero, Nat.pow_zero, Nat.div_one] using
        bv_byte_shr_and v 0 (by decide)
    rw [h3, bv_byte_shr_and v 16 (by decide), bv_byte_shr_and v 8 (by decide), hlo]; rfl

#assert_std3 cw_write_u24_be_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.HandshakeClient
