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
# FrameCalc V2.9 Functional Proof for `bssl_cbs_get_u16`

Proves `bssl_cbs_get_u16_wp` against `Spec.Crypto.Bytestring.Cbs.bsslCbsGetU16Spec` (supporting
RAM/`.rodata`, `region outPtr 2`, and short-input rejection) and `bssl_cbs_get_u16_nonvacuous`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbs
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
open scoped LeanQbe.T.FC

/-- `bssl_cbs_get_u16(cbs, out)` decodes big-endian `UInt16` from RAM/`.rodata` and advances `CBS`,
or fails closed (`0#32`) without touching `out` or `cbs->data`. -/
public theorem bssl_cbs_get_u16_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslCbsGetU16Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_cbs_get_u16_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, hbody⟩
  unfold Func.wpRoInd bssl_cbs_get_u16_body
  by_cases hlt : cbs.len.toNat < 2
  · rw [ite_eq_left hlt] at hbody; rcases hbody with ⟨⟨R, hm⟩, hQ⟩
    have hbv : cbs.len < 2#64 := by rw [BitVec.lt_def]; exact hlt
    sym => fsteps
  · rw [ite_eq_right hlt] at hbody; rcases hbody with ⟨bs, R, hlen, hread, hm, hpost⟩
    have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
    rcases bs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
    · simp at hlen; omega
    · simp at hlen; omega
    · simp only [CbsSpec.init, CbsSpec.getU16] at hpost
      have hge : ¬ (cbs.len < 2#64) := by simp [BitVec.lt_def]; omega
      obtain ⟨out0, hmOut⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 2) h)
        (by fperm hm : (region outPtr 2 ⋆ (Eq (cbs.At cbsPtr) ⋆ R)) m))
      have hmC : (Eq (cbs.At cbsPtr) ⋆ cell (t := i16) outPtr out0 ⋆ R) m := by fperm hmOut
      clear hm hmOut
      rcases hread with ⟨R_d, hm_d⟩ | ⟨hdisj, R_ro, hro⟩
      · sym => fsteps; tactic =>
          simp (config := { zetaDelta := true }) only [List.drop_zero, List.drop_succ_cons,
            List.take_succ_cons, List.take_zero, FC.ofInt_ofBytes_singleton] at *
          rw [← cbs_decode_u16_eq]; framecalc
      · sym => fsteps; tactic =>
          simp (config := { zetaDelta := true }) only [List.drop_zero, List.drop_succ_cons,
            List.take_succ_cons, List.take_zero, FC.ofInt_ofBytes_singleton] at *
          rw [← cbs_decode_u16_eq]; framecalc

/-- Non-vacuous witness: `bssl_cbs_get_u16` decodes `0x1301` from `[0x13, 0x01, 0xff]`. -/
public theorem bssl_cbs_get_u16_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) (m : Mem 64)
    (hm : (Eq (({ data := 0x20000#64, len := 3#64 } : CBS).At 0x10000#64) ⋆
      Eq (([0x13, 0x01, 0xff] : List UInt8).At 0x20000#64) ⋆ cell (t := i16) 0x30000#64 0#16) m) :
    Func.wpRoInd ro Γ Ψ bssl_cbs_get_u16_body (0x10000#64, 0x30000#64, ()) m
      (fun r m' => r.1 = 1#32 ∧
        (Eq (({ data := 0x20002#64, len := 1#64 } : CBS).At 0x10000#64) ⋆
          cell (t := i16) 0x30000#64 0x1301#16 ⋆
          Eq (([0x13, 0x01, 0xff] : List UInt8).At 0x20000#64)) m')
      (fun _ _ _ _ => False) := by
  refine bssl_cbs_get_u16_wp ro Γ Ψ _ _ _ _ ⟨{ data := 0x20000#64, len := 3#64 }, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨[0x13, 0x01, 0xff], Eq (([0x13, 0x01, 0xff] : List UInt8).At 0x20000#64), rfl,
    Or.inl ⟨Eq (({ data := 0x20000#64, len := 3#64 } : CBS).At 0x10000#64) ⋆
      cell (t := i16) 0x30000#64 0#16, by fperm hm⟩, ?_, fun m' hm' => ⟨rfl, hm'⟩⟩
  have hr := sep_mono (fun _ h => cell_bits_to_region (b := 2) (by decide) h)
    (by fperm hm : (cell (t := i16) 0x30000#64 0#16 ⋆
      (Eq (({ data := 0x20000#64, len := 3#64 } : CBS).At 0x10000#64) ⋆
        Eq (([0x13, 0x01, 0xff] : List UInt8).At 0x20000#64))) m)
  fperm hr

#assert_std3 bssl_cbs_get_u16_wp
#assert_std3 bssl_cbs_get_u16_nonvacuous

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs
