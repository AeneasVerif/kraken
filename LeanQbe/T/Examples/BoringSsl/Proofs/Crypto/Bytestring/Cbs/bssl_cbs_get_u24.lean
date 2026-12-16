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
# FrameCalc V2.9 Functional Proof for `bssl_cbs_get_u24`

Proves `bssl_cbs_get_u24_wp` against `Spec.Crypto.Bytestring.Cbs.bsslCbsGetU24Spec` (supporting
RAM/`.rodata`, `region outPtr 4`, and short-input rejection) and `bssl_cbs_get_u24_nonvacuous`.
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

/-- `bssl_cbs_get_u24(cbs, out)` decodes big-endian 24-bit `UInt32` from RAM/`.rodata` and
advances `CBS`, or fails closed (`0#32`) without touching `out` or `cbs->data`. -/
public theorem bssl_cbs_get_u24_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ a m Q X, bsslCbsGetU24Spec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_cbs_get_u24_body a m Q X := by
  rintro ⟨cbsPtr, outPtr, ⟨⟩⟩ m Q X ⟨cbs, hbody⟩
  unfold Func.wpRoInd bssl_cbs_get_u24_body
  by_cases hlt : cbs.len.toNat < 3
  · rw [ite_eq_left hlt] at hbody; rcases hbody with ⟨⟨R, hm⟩, hQ⟩
    have hbv : cbs.len < 3#64 := by rw [BitVec.lt_def]; exact hlt
    sym => fsteps
  · rw [ite_eq_right hlt] at hbody; rcases hbody with ⟨bs, R, hlen, hread, hm, hpost⟩
    have hfit : bs.length ≤ 2 ^ 64 := hlen ▸ Nat.le_of_lt cbs.len.isLt
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩
    · simp at hlen; omega
    · simp at hlen; omega
    · simp at hlen; omega
    · simp only [CbsSpec.init, CbsSpec.getU24] at hpost
      have hge : ¬ (cbs.len < 3#64) := by simp [BitVec.lt_def]; omega
      obtain ⟨out0, hmOut⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 4) h)
        (by fperm hm : (region outPtr 4 ⋆ (Eq (cbs.At cbsPtr) ⋆ R)) m))
      have hmC : (Eq (cbs.At cbsPtr) ⋆ cell (t := i32) outPtr out0 ⋆ R) m := by fperm hmOut
      clear hm hmOut
      rcases hread with ⟨R_d, hm_d⟩ | ⟨hdisj, R_ro, hro⟩
      · sym => fsteps; tactic =>
          simp (config := { zetaDelta := true }) only [List.drop_zero, List.drop_succ_cons,
            List.take_succ_cons, List.take_zero, FC.ofInt_ofBytes_singleton] at *
          rw [← cbs_decode_u24_eq]; framecalc
      · sym => fsteps; tactic =>
          simp (config := { zetaDelta := true }) only [List.drop_zero, List.drop_succ_cons,
            List.take_succ_cons, List.take_zero, FC.ofInt_ofBytes_singleton] at *
          rw [← cbs_decode_u24_eq]; framecalc

/-- Non-vacuous witness: `bssl_cbs_get_u24` decodes `0x010203` from `[0x01, 0x02, 0x03, 0xff]`. -/
public theorem bssl_cbs_get_u24_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) (m : Mem 64)
    (hm : (Eq (({ data := 0x20000#64, len := 4#64 } : CBS).At 0x10000#64) ⋆
      Eq (([0x01, 0x02, 0x03, 0xff] : List UInt8).At 0x20000#64) ⋆
      cell (t := i32) 0x30000#64 0#32) m) :
    Func.wpRoInd ro Γ Ψ bssl_cbs_get_u24_body (0x10000#64, 0x30000#64, ()) m
      (fun r m' => r.1 = 1#32 ∧
        (Eq (({ data := 0x20003#64, len := 1#64 } : CBS).At 0x10000#64) ⋆
          cell (t := i32) 0x30000#64 0x010203#32 ⋆
          Eq (([0x01, 0x02, 0x03, 0xff] : List UInt8).At 0x20000#64)) m')
      (fun _ _ _ _ => False) := by
  refine bssl_cbs_get_u24_wp ro Γ Ψ _ _ _ _ ⟨{ data := 0x20000#64, len := 4#64 }, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨[0x01, 0x02, 0x03, 0xff], Eq (([0x01, 0x02, 0x03, 0xff] : List UInt8).At 0x20000#64), rfl,
    Or.inl ⟨Eq (({ data := 0x20000#64, len := 4#64 } : CBS).At 0x10000#64) ⋆
      cell (t := i32) 0x30000#64 0#32, by fperm hm⟩, ?_, fun m' hm' => ⟨rfl, hm'⟩⟩
  have hr := sep_mono (fun _ h => cell_bits_to_region (b := 4) (by decide) h)
    (by fperm hm : (cell (t := i32) 0x30000#64 0#32 ⋆
      (Eq (({ data := 0x20000#64, len := 4#64 } : CBS).At 0x10000#64) ⋆
        Eq (([0x01, 0x02, 0x03, 0xff] : List UInt8).At 0x20000#64))) m)
  fperm hr

#assert_std3 bssl_cbs_get_u24_wp
#assert_std3 bssl_cbs_get_u24_nonvacuous

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbs
