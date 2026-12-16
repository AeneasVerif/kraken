/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbb
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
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
# FrameCalc V2.9 Functional Proof for `bssl_cbb_init_fixed`

Proves `bssl_cbb_init_fixed_wp` against `Spec.Crypto.Bytestring.Cbb.bsslCbbInitFixedSpec` and
`bssl_cbb_init_fixed_nonvacuous`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bytestring.Cbb
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbb
open scoped LeanQbe.T.FC

/-- `bssl_cbb_init_fixed(cbb, buf, cap)` rejects null `cbb` or zeroes & initializes root `CBB`. -/
public theorem bssl_cbb_init_fixed_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslCbbInitFixedSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_cbb_init_fixed_body a m Q X := by
  rintro ⟨cbbPtr, bufPtr, cap, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_cbb_init_fixed_body
  by_cases hnull : cbbPtr = 0#64
  · rw [bsslCbbInitFixedSpec, ite_eq_left hnull] at hspec; subst hnull; sym => fsteps
  · rw [bsslCbbInitFixedSpec, ite_eq_right hnull] at hspec; rcases hspec with ⟨R, hm, hQ⟩
    sym =>
      fsteps; fcall! hZero
      ftactic =>
        have hmRoot := zero48_to_root cbbPtr hm; clear hm; unfold bsslCbbRootHdr at hmRoot hQ
      fsteps; tactic =>
        have hz1 : ((0#32 : BitVec 32) &&& 4294967294#32) ||| 0#32 = 0#32 := by decide
        have hz2 : ((0#32 : BitVec 32) &&& 4294967293#32) ||| 0#32 = 0#32 := by decide
        simp only [hz1, hz2] at *; framecalc

/-- Non-vacuous witness: `bssl_cbb_init_fixed` initializes a 48B region at `0x10000`. -/
public theorem bssl_cbb_init_fixed_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    Func.wpRoInd ro Γ Ψ bssl_cbb_init_fixed_body (0x10000#64, 0x30000#64, 64#64, ())
      ((List.replicate 48 (0 : UInt8)).At 0x10000#64)
      (fun r m' => r.1 = 1#32 ∧
        (bsslCbbRootHdr 0x10000#64 0#64 ⋆
          Eq (({ buf := 0x30000#64, len := 0#64, cap := 64#64, _bf_24 := 0#32, _pad0 := 0#32 } :
            cbb_buffer_st).At 0x10010#64)) m')
      (fun _ _ _ _ => False) := by
  refine bssl_cbb_init_fixed_wp ro Γ Ψ hZero _ _ _ _ ?_
  rw [bsslCbbInitFixedSpec, ite_eq_right (by decide)]
  refine ⟨emp, by rw [sep_emp]; exact ⟨List.replicate 48 0, rfl, rfl⟩,
    fun m' hm' => ⟨rfl, by rw [sep_emp] at hm'; exact hm'⟩⟩

#assert_std3 bssl_cbb_init_fixed_wp
#assert_std3 bssl_cbb_init_fixed_nonvacuous

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb
