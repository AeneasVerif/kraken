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
# FrameCalc V2.9 Functional Proof for `bssl_cbb_finish`

Proves `bssl_cbb_finish_wp` against `Spec.Crypto.Bytestring.Cbb.bsslCbbFinishSpec` (rejecting null
`cbb` or `is_child ≠ 0`, flushing arbitrary-depth pending children, exporting `out_data`/`out_len`
into optional `region _ 8`, and clearing `cbb->u.base.buf := 0`).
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
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbb
open scoped LeanQbe.T.FC

/-- `bssl_cbb_finish(cbb, out_data, out_len)` rejects null/child `cbb`, flushes pending children,
exports `(*out_data, *out_len)`, and clears `base.buf := 0`. -/
public theorem bssl_cbb_finish_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hFlush : Γ.Has "bssl_cbb_flush" bsslCbbFlushSpec) :
    ∀ a m Q X, bsslCbbFinishSpec a m Q X → Func.wpRoInd ro Γ Ψ bssl_cbb_finish_body a m Q X := by
  rintro ⟨cbbPtr, outDataPtr, outLenPtr, ⟨⟩⟩ m Q X hspec
  unfold Func.wpRoInd bssl_cbb_finish_body
  by_cases hcNull : cbbPtr = 0#64
  · rw [bsslCbbFinishSpec, ite_eq_left hcNull] at hspec; subst hcNull; sym => fsteps
  rw [bsslCbbFinishSpec, ite_eq_right hcNull] at hspec
  rcases hspec with ⟨ic, R, hicNz, hm, hQ⟩ | ⟨⟨R0, hm0⟩, hfl⟩
  · have hsext : BitVec.signExtend 32 ic ≠ 0#32 := fun h =>
      hicNz (BitVec.eq_of_getLsbD_eq fun i hi => by
        have h0 := congrArg (·.getLsbD i) h
        simp only [BitVec.getLsbD_signExtend, show i < 32 by omega, show i < 8 by omega,
          decide_true, Bool.true_and, show (0#32).getLsbD i = false by simp] at h0
        simpa using h0)
    sym => fsteps
  · sym =>
      fsteps; ftactic =>
        refine wpRoInd_cbb_flush_then hFlush hfl fun m1 _ _ hcont => ?_
        rcases hcont with ⟨base, R, hm1, hQ⟩
        by_cases hdNull : outDataPtr = 0#64 <;> by_cases hlNull : outLenPtr = 0#64
        · simp only [hdNull, hlNull, ↓reduceIte, sep_emp] at hm1 hQ
          exact (by sym => fsteps; framecalc)
        · simp only [hdNull, hlNull, ↓reduceIte] at hm1 hQ
          obtain ⟨l0, hm1'⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h)
            (by fperm hm1 : (region outLenPtr 8 ⋆
              (bsslCbbRootHdr cbbPtr 0#64 ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆ R)) m1))
          change (cell64 outLenPtr l0 ⋆
            (bsslCbbRootHdr cbbPtr 0#64 ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆ R)) m1 at hm1'
          clear hm1
          exact (by sym => fsteps; framecalc)
        · simp only [hdNull, hlNull, ↓reduceIte, sep_emp] at hm1 hQ
          obtain ⟨d0, hm1'⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h)
            (by fperm hm1 : (region outDataPtr 8 ⋆
              (bsslCbbRootHdr cbbPtr 0#64 ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆ R)) m1))
          change (cell64 outDataPtr d0 ⋆
            (bsslCbbRootHdr cbbPtr 0#64 ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆ R)) m1 at hm1'
          clear hm1
          exact (by sym => fsteps; framecalc)
        · simp only [hdNull, hlNull, ↓reduceIte] at hm1 hQ
          obtain ⟨d0, hm1a⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h)
            (by fperm hm1 : (region outDataPtr 8 ⋆
              (bsslCbbRootHdr cbbPtr 0#64 ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆
                region outLenPtr 8 ⋆ R)) m1))
          change (cell64 outDataPtr d0 ⋆
            (bsslCbbRootHdr cbbPtr 0#64 ⋆ Eq (base.At (cbbPtr + 16#64)) ⋆
              region outLenPtr 8 ⋆ R)) m1 at hm1a
          obtain ⟨l0, hm1b⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h)
            (by fperm hm1a : (region outLenPtr 8 ⋆
              (cell64 outDataPtr d0 ⋆ bsslCbbRootHdr cbbPtr 0#64 ⋆
                Eq (base.At (cbbPtr + 16#64)) ⋆ R)) m1))
          change (cell64 outLenPtr l0 ⋆
            (cell64 outDataPtr d0 ⋆ bsslCbbRootHdr cbbPtr 0#64 ⋆
              Eq (base.At (cbbPtr + 16#64)) ⋆ R)) m1 at hm1b
          clear hm1 hm1a
          exact (by sym => fsteps; framecalc)

#assert_std3 bssl_cbb_finish_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bytestring.Cbb
