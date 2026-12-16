/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbb
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbb
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb.Basic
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
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Functional Proof for `bssl_cbb_add_u8`

Proves `bssl_cbb_add_u8_wp` against `Spec.Crypto.Bytestring.Cbb.bsslCbbAddU8Spec` (root or child
`CBB`, zero spatial `region 0#64 1`, pure `nullReserved` gated on success).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbb
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbb
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- `bssl_cbb_add_u8(cbb, v)` appends `[UInt8.ofNat v.toNat]` via `bssl_cbb_add_bytes` with zero
spatial `region 0#64 1`. -/
public theorem bssl_cbb_add_u8_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hAdd : Γ.Has "bssl_cbb_add_bytes" (bsslCbbAddBytesSpec ro)) :
    ∀ a m Q X, bsslCbbAddU8Spec ro a m Q X → Func.wpRoInd ro Γ Ψ bssl_cbb_add_u8_body a m Q X := by
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X hpre
  unfold Func.wpRoInd bssl_cbb_add_u8_body
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩
    fun p bs _ hbsL hroDisj m_all hmAll done hdone => ?_
  sym => fsteps; ftactic =>
    refine cbb_add_fixed_bytes_stack (dataBs := [UInt8.ofNat v.toNat]) (m := m) hAdd
      (by simp) (by simp)
      (cbb_bytesAt_inter_ro_eq_empty hroDisj (by simp [hbsL]))
      ?_ (fun res m_out h => hdone res m_out (by
        rcases h with ⟨m', hm', hq⟩; exact ⟨m', hm', by sym => fsteps⟩))
      hpre
    refine sep_eq_target_r (by framecalc) ?_; fold_pk
    rw [toBytes_1_bv8]

#assert_std3 bssl_cbb_add_u8_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb
