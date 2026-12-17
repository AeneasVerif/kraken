/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.Tls13PskMtls
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls.Basic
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
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 WP Proof of `bssl_tls13_add_psk_modes_ext`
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

/-- WP soundness proof for `bssl_tls13_add_psk_modes_ext` against `bsslTls13AddPskModesExtSpec`. -/
public theorem bssl_tls13_add_psk_modes_ext_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hW16 : Γ.Has "pm_write_u16" pmWriteU16Spec) :
    ∀ a m Q X, bsslTls13AddPskModesExtSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_add_psk_modes_ext_body a m Q X := by
  rintro ⟨outPtr, posPtr, cap, ⟨⟩⟩ m Q X hPre
  dsimp only [bsslTls13AddPskModesExtSpec] at hPre
  unfold Func.wpRoInd bssl_tls13_add_psk_modes_ext_body
  by_cases hnull : outPtr = 0#64 ∨ posPtr = 0#64
  · rw [ite_eq_left hnull] at hPre
    rcases hnull with rfl | rfl <;> sym => fsteps
  · rw [ite_eq_right hnull] at hPre
    rcases not_or.mp hnull with ⟨houtNz, hposNz⟩
    rcases hPre with ⟨pos, R0, hm0, hbody⟩
    by_cases hcap : cap.toNat < pos.toNat ∨ cap.toNat - pos.toNat < 6
    · rw [ite_eq_left hcap] at hbody
      rcases hcap with hgt | hlt6
      · have hgtBv : cap < pos := by rw [BitVec.lt_def]; exact hgt
        sym => fsteps
      · by_cases hgt : cap.toNat < pos.toNat
        · have hgtBv : cap < pos := by rw [BitVec.lt_def]; exact hgt
          sym => fsteps
        · have hleBv : ¬ cap < pos := by rw [BitVec.lt_def]; omega
          have hsub : cap - pos < 6#64 := by
            rw [BitVec.lt_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]; exact hlt6
          sym => fsteps
    · rw [ite_eq_right hcap] at hbody
      rcases not_or.mp hcap with ⟨hgePos, hge6⟩
      rcases hbody with ⟨R, hm, hQ⟩
      clear hm0
      have hleBv : ¬ cap < pos := by rw [BitVec.lt_def]; omega
      have hultF : BitVec.ult cap pos = false := by
        rw [BitVec.ult]; exact decide_eq_false (by omega)
      have hsubGe : ¬ (cap - pos < 6#64) := by
        rw [BitVec.lt_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega),
          show (6#64).toNat = 6 from rfl]; omega
      have hsubF : BitVec.ult (cap - pos) 6#64 = false := by
        rw [BitVec.ult, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega),
          show (6#64).toNat = 6 from rfl]; exact decide_eq_false (by omega)
      have hsp1 : region (outPtr + pos) 6 =
          (region (outPtr + pos) 2 ⋆ region (outPtr + pos + 2#64) 4) :=
        region_split_eq (by decide) (by decide)
      have hsp2 : region (outPtr + pos + 2#64) 4 =
          (region (outPtr + pos + 2#64) 2 ⋆ region (outPtr + pos + 4#64) 2) := by
        have h : region (outPtr + pos + 2#64) 4 =
            (region (outPtr + pos + 2#64) 2 ⋆ region (outPtr + pos + 2#64 + 2#64) 2) :=
          region_split_eq (by decide) (by decide)
        simpa [BitVec.add_assoc] using h
      have hsp3 : region (outPtr + pos + 4#64) 2 =
          (region (outPtr + pos + 4#64) 1 ⋆ region (outPtr + pos + 5#64) 1) := by
        have h : region (outPtr + pos + 4#64) 2 =
            (region (outPtr + pos + 4#64) 1 ⋆ region (outPtr + pos + 4#64 + 1#64) 1) :=
          region_split_eq (by decide) (by decide)
        simpa [BitVec.add_assoc] using h
      rw [hsp1, hsp2, hsp3] at hm
      obtain ⟨b4, hm4⟩ := region_to_cell_bits (w := 8) rfl rfl
        (by fperm hm : (region (outPtr + pos + 4#64) 1 ⋆ _) m)
      obtain ⟨b5, hm'⟩ := region_to_cell_bits (w := 8) rfl rfl
        (by fperm hm4 : (region (outPtr + pos + 5#64) 1 ⋆ _) m)
      clear hm hm4
      sym =>
        fsteps; ftactic =>
          refine FC.Head.head_wpRoInd_call rfl (hW16 _ _ _ _ ?_)
          dsimp only [pmWriteU16Spec, vals, Arg.val]
          refine ⟨_, by framecalc, fun m1 hm1 => ?_⟩
          sym =>
            fsteps; ftactic =>
              refine FC.Head.head_wpRoInd_call rfl (hW16 _ _ _ _ ?_)
              dsimp only [pmWriteU16Spec, vals, Arg.val]
              refine ⟨_, by rw [BitVec.add_assoc]; framecalc, fun m2 hm2 => ?_⟩
              sym => fsteps; tactic =>
                have hwire : pskModesExtWire =
                    pmWriteU16Bytes 0x002d#16 ++ pmWriteU16Bytes 2#16 ++ [1] ++ [1] := by decide
                have hc1 : ∀ q : BitVec 64,
                    cell (t := i8) q 1#8 = Eq (([1] : List UInt8).At q) := by
                  intro q; funext mx
                  dsimp only [cell, bytes, Ty.bytes, Ty.size, toBits]
                  have : Int.toBytes 1 (BitVec.setWidth 8 (1#8)).toInt = [1] := by decide
                  rw [this]
                have hcat : Eq (pskModesExtWire.At (outPtr + pos)) =
                    (Eq ((pmWriteU16Bytes 0x002d#16).At (outPtr + pos)) ⋆
                     Eq ((pmWriteU16Bytes 2#16).At (outPtr + pos + 2#64)) ⋆
                     cell (t := i8) (outPtr + pos + 4#64) 1#8 ⋆
                     cell (t := i8) (outPtr + pos + 5#64) 1#8) := by
                  rw [hwire, List.append_assoc, List.append_assoc,
                    Mem.At_append_sep _ _ (outPtr + pos) (by decide)]
                  rw [show (pmWriteU16Bytes 0x002d#16).length = 2 from rfl,
                    Mem.At_append_sep _ _ (outPtr + pos + 2#64) (by decide),
                    show (pmWriteU16Bytes 2#16).length = 2 from rfl]
                  simp only [BitVec.add_assoc, show (2#64 : BitVec 64) + 2#64 = 4#64 from rfl]
                  rw [Mem.At_append_sep _ _ (outPtr + (pos + 4#64)) (by decide),
                    show ([1] : List UInt8).length = 1 from rfl, hc1, hc1]
                  simp only [BitVec.add_assoc, show (4#64 : BitVec 64) + 1#64 = 5#64 from rfl]
                  funext m'; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
                simp only [show BitVec.setWidth 16 (45 : BitVec 32) = 0x002d#16 from rfl,
                  show BitVec.setWidth 16 (2 : BitVec 32) = 2#16 from rfl] at *
                rw [hcat]; framecalc

#assert_std3 bssl_tls13_add_psk_modes_ext_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
