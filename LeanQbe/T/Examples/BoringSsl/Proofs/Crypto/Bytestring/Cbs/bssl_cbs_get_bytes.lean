/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbs
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs.Basic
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
# FrameCalc V2.9 Functional Proof for `bssl_cbs_get_bytes`

Proves `bssl_cbs_get_bytes_wp` against `Spec.Crypto.Bytestring.Cbs.bsslCbsGetBytesSpec` (never
dereferencing `cbs->data`, accepting uninitialized `region outPtr 16`) and
`bssl_cbs_get_bytes_nonvacuous`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbs
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
open scoped LeanQbe.T.FC

/-- `bssl_cbs_get_bytes(cbs, out, n)` splits `n` bytes into `out` and advances `cbs` without
dereferencing `cbs->data`, or fails closed (`0#32`). -/
public theorem bssl_cbs_get_bytes_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslCbsGetBytesSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_cbs_get_bytes_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, n, ⟨⟩⟩ m Q X ⟨cbs, hbody⟩
  unfold Func.wpRoInd bssl_cbs_get_bytes_body
  by_cases hlt : cbs.len.toNat < n.toNat
  · rw [ite_eq_left hlt] at hbody; rcases hbody with ⟨⟨R, hm⟩, hQ⟩
    have hbv : cbs.len < n := by rw [BitVec.lt_def]; exact hlt
    sym => fsteps
  · rw [ite_eq_right hlt] at hbody; rcases hbody with ⟨R, hm, hQ⟩
    obtain ⟨out0, hmOut⟩ := region16_to_cbs outPtr
      (by fperm hm : (region outPtr 16 ⋆ (Eq (cbs.At cbsPtr) ⋆ R)) m)
    have hmC : (Eq (cbs.At cbsPtr) ⋆ Eq (out0.At outPtr) ⋆ R) m := by fperm hmOut
    clear hm hmOut
    have hbv : ¬ (cbs.len < n) := by rw [BitVec.lt_def]; exact hlt
    by_cases hz : n = 0#64
    · subst hz; sym => fsteps; tactic => simp only [BitVec.add_zero]; framecalc
    · sym => fsteps; framecalc

/-- Non-vacuous witness: `bssl_cbs_get_bytes` splits 2 bytes out of a 5-byte `CBS`. -/
public theorem bssl_cbs_get_bytes_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (m : Mem 64)
    (hm : (Eq (({ data := 0x20000#64, len := 5#64 } : CBS).At 0x10000#64) ⋆
      region 0x30000#64 16) m) :
    Func.wpRoInd ro Γ Ψ bssl_cbs_get_bytes_body (0x10000#64, 0x30000#64, 2#64, ()) m
      (fun r m' => r.1 = 1#32 ∧
        (Eq (({ data := 0x20002#64, len := 3#64 } : CBS).At 0x10000#64) ⋆
          Eq (({ data := 0x20000#64, len := 2#64 } : CBS).At 0x30000#64)) m')
      (fun _ _ _ _ => False) := by
  refine bssl_cbs_get_bytes_wp ro Γ Ψ _ _ _ _ ⟨{ data := 0x20000#64, len := 5#64 }, ?_⟩
  rw [ite_eq_right (by decide)]
  exact ⟨emp, by rw [sep_emp]; exact hm, fun m' hm' => ⟨rfl, by rw [sep_emp] at hm'; exact hm'⟩⟩

#assert_std3 bssl_cbs_get_bytes_wp
#assert_std3 bssl_cbs_get_bytes_nonvacuous

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs
