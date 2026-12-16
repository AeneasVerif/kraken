/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem.Basic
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
# FrameCalc V2.9 Functional Proof for `bssl_store_u16_be`

Proves `bssl_store_u16_be_wp` against `Spec.Crypto.Mem.bsslStoreU16BeSpec` and
`bssl_store_u16_be_nonvacuous`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-- `bssl_store_u16_be(p, v)` writes `Ref.encodeU16BE v.toNat` into `region p 2`. -/
public theorem bssl_store_u16_be_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslStoreU16BeSpec a m Q X → Func.wpRoInd ro Γ Ψ bssl_store_u16_be_body a m Q X := by
  rintro ⟨p, v, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  obtain ⟨bs, hbsL, hm0⟩ := region_sep_elim hm; clear hm
  unfold Func.wpRoInd bssl_store_u16_be_body
  sym => fsteps; tactic =>
    refine sep_eq_target (by framecalc) ?_; fold_pk
    have h2 := write_2_eq bs 0 (((v.setWidth 32).sshiftRight 8 &&& 255#32).setWidth 8)
      ((v.setWidth 32 &&& 255#32).setWidth 8) (by omega)
    simp only [List.take_zero, List.nil_append, Nat.zero_add,
      List.drop_eq_nil_of_le (by omega : bs.length ≤ 2), List.append_nil] at h2
    have hlo : ((v.setWidth 32 &&& 255#32).setWidth 8).toNat = v.toNat % 256 := by
      have h := bv_low_byte (v.setWidth 32) (by decide)
      have hv : (v.setWidth 32).toNat = v.toNat := by
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]
      simpa [hv] using h
    rw [h2, bv16_shr8_and_ff, hlo]; rfl

/-- Non-vacuous witness: `bssl_store_u16_be` encodes `0x1301#16` as `[0x13, 0x01]`. -/
public theorem bssl_store_u16_be_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    Func.wpRoInd ro Γ Ψ bssl_store_u16_be_body (0x20000#64, 0x1301#16, ())
      (([0, 0] : List UInt8).At 0x20000#64)
      (fun () m' => m' = ([0x13, 0x01] : List UInt8).At 0x20000#64) (fun _ _ _ _ => False) := by
  refine bssl_store_u16_be_wp ro Γ Ψ _ _ _ _ ⟨emp, by rw [sep_emp]; exact ⟨[0, 0], rfl, rfl⟩,
    fun m' hm' => by simp only [sep_emp, encodeU16BE] at hm'; exact hm'.symm⟩

#assert_std3 bssl_store_u16_be_wp
#assert_std3 bssl_store_u16_be_nonvacuous

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Mem
