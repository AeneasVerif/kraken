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
# FrameCalc V2.9 WP Proof of `bssl_tls13_add_sh_psk_ext`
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

/-- WP soundness proof for `bssl_tls13_add_sh_psk_ext` against `bsslTls13AddShPskExtSpec`. -/
public theorem bssl_tls13_add_sh_psk_ext_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hW16 : Γ.Has "pm_write_u16" pmWriteU16Spec) :
    ∀ a m Q X, bsslTls13AddShPskExtSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_add_sh_psk_ext_body a m Q X := by
  rintro ⟨selId, outPtr, posPtr, cap, ⟨⟩⟩ m Q X hPre
  dsimp only [bsslTls13AddShPskExtSpec] at hPre
  unfold Func.wpRoInd bssl_tls13_add_sh_psk_ext_body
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
      rw [hsp1, hsp2] at hm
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
              sym =>
                fsteps; ftactic =>
                  refine FC.Head.head_wpRoInd_call rfl (hW16 _ _ _ _ ?_)
                  dsimp only [pmWriteU16Spec, vals, Arg.val]
                  refine ⟨_, by rw [BitVec.add_assoc]; framecalc, fun m3 hm3 => ?_⟩
                  sym => fsteps; tactic =>
                    have hwire : shPskExtWire selId =
                        pmWriteU16Bytes 0x0029#16 ++ pmWriteU16Bytes 2#16 ++
                          pmWriteU16Bytes selId := by
                      dsimp only [shPskExtWire, Ref.PskMtls.extPreSharedKeyServer,
                        Ref.PskMtls.PreSharedKeyServerHello.encode, Ref.Rfc8446.Extension.encode,
                        Ref.Rfc8446.vecU16, pmWriteU16Bytes]
                      simp [List.append_assoc]; rfl
                    have hcat : Eq ((shPskExtWire selId).At (outPtr + pos)) =
                        (Eq ((pmWriteU16Bytes 0x0029#16).At (outPtr + pos)) ⋆
                         Eq ((pmWriteU16Bytes 2#16).At (outPtr + pos + 2#64)) ⋆
                         Eq ((pmWriteU16Bytes selId).At (outPtr + pos + 4#64))) := by
                      rw [hwire, List.append_assoc,
                        Mem.At_append_sep _ _ (outPtr + pos)
                          (by simp [pmWriteU16Bytes, Ref.encodeU16BE])]
                      rw [show (pmWriteU16Bytes 0x0029#16).length = 2 from rfl,
                        Mem.At_append_sep _ _ (outPtr + pos + 2#64)
                          (by simp [pmWriteU16Bytes, Ref.encodeU16BE]),
                        show (pmWriteU16Bytes 2#16).length = 2 from rfl]
                      simp only [BitVec.add_assoc, show (2#64 : BitVec 64) + 2#64 = 4#64 from rfl]
                      funext m'; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
                    simp only [show BitVec.setWidth 16 (41 : BitVec 32) = 0x0029#16 from rfl,
                      show BitVec.setWidth 16 (2 : BitVec 32) = 2#16 from rfl] at *
                    rw [hcat]; framecalc

#assert_std3 bssl_tls13_add_sh_psk_ext_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
