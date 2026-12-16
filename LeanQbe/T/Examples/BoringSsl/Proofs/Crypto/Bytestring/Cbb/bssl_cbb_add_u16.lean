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
# FrameCalc V2.9 Functional Proof for `bssl_cbb_add_u16`

Proves `bssl_cbb_add_u16_wp` against `Spec.Crypto.Bytestring.Cbb.bsslCbbAddU16Spec` (root or child
`CBB`, zero spatial `region 0#64 1`, pure `nullReserved` gated on success).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbb
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbb
open LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
open scoped LeanQbe.T.FC

/-- `bssl_cbb_add_u16(cbb, v)` appends big-endian `Ref.encodeU16BE v.toNat` via `bssl_cbb_add_bytes`
with zero spatial `region 0#64 1`. -/
public theorem bssl_cbb_add_u16_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hAdd : Γ.Has "bssl_cbb_add_bytes" (bsslCbbAddBytesSpec ro)) :
    ∀ a m Q X, bsslCbbAddU16Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_cbb_add_u16_body a m Q X := by
  rintro ⟨cbbPtr, v, ⟨⟩⟩ m Q X hpre
  unfold Func.wpRoInd bssl_cbb_add_u16_body
  refine FC.Head.head_wpRoInd_stackalloc_direct ⟨by decide, by decide, by decide⟩
    fun p bs _ hbsL hroDisj m_all hmAll done hdone => ?_
  sym => fsteps; ftactic =>
    have hlo : ((v.setWidth 32 &&& 255#32).setWidth 8).toNat = v.toNat % 256 := by
      have h := bv_low_byte (v.setWidth 32) (by decide)
      have hv : (v.setWidth 32).toNat = v.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]
      simpa [hv] using h
    refine cbb_add_fixed_bytes_stack (dataBs := encodeU16BE v.toNat) (m := m) hAdd
      (by simp [encodeU16BE]) (by simp [encodeU16BE])
      (cbb_bytesAt_inter_ro_eq_empty hroDisj (by simp [encodeU16BE]; omega))
      ?_ (fun res m_out h => hdone res m_out (by
        rcases h with ⟨m', hm', hq⟩; exact ⟨m', hm', by sym => fsteps⟩))
      hpre
    refine sep_eq_target_r (by framecalc) ?_; fold_pk
    have h2 := write_2_eq (Int.toBytes 2 (0#16).toInt) 0
      (((v.setWidth 32).sshiftRight 8 &&& 255#32).setWidth 8)
      ((v.setWidth 32 &&& 255#32).setWidth 8) (by decide)
    simp only [List.take_zero, List.nil_append, Nat.zero_add,
      List.drop_eq_nil_of_le (by decide : (Int.toBytes 2 (0#16).toInt).length ≤ 2),
      List.append_nil] at h2
    rw [h2, bv16_shr8_and_ff, hlo]; rfl

#assert_std3 bssl_cbb_add_u16_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb
