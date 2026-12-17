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
# FrameCalc V2.9 WP Proof of `bssl_tls13_parse_sh_psk_ext`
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

/-- WP soundness proof for `bssl_tls13_parse_sh_psk_ext` against `bsslTls13ParseShPskExtSpec ro`. -/
public theorem bssl_tls13_parse_sh_psk_ext_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hR16 : Γ.Has "pm_read_u16" (pmReadU16Spec ro)) :
    ∀ a m Q X, bsslTls13ParseShPskExtSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_parse_sh_psk_ext_body a m Q X := by
  rintro ⟨dataPtr, dataLen, numOffered, outSelPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [bsslTls13ParseShPskExtSpec] at hPre
  unfold Func.wpRoInd bssl_tls13_parse_sh_psk_ext_body
  by_cases hout : outSelPtr = 0#64
  · rw [ite_eq_left hout] at hPre; subst hout; sym => fsteps
  · rw [ite_eq_right hout] at hPre
    by_cases hnum : numOffered = 0#16
    · rw [ite_eq_left hnum] at hPre; subst hnum; sym => fsteps
    · rw [ite_eq_right hnum] at hPre
      have hnum32 : numOffered.setWidth 32 ≠ 0#32 := fun he =>
        hnum (by have := congrArg (BitVec.setWidth 16) he; simpa using this)
      by_cases hbad : dataPtr = 0#64 ∨ dataLen ≠ 2#64
      · rw [ite_eq_left hbad] at hPre
        rcases hbad with rfl | hne2
        · sym => fsteps
        · by_cases hd : dataPtr = 0#64
          · subst hd; sym => fsteps
          · sym => fsteps
      · rw [ite_eq_right hbad] at hPre
        rcases not_or.mp hbad with ⟨hdataNz, hlen2⟩
        have hlenEq : dataLen = 2#64 := Classical.byContradiction hlen2
        subst hlenEq
        rcases hPre with ⟨b0, b1, R, hbr, hbody⟩
        sym =>
          fsteps; ftactic =>
            refine FC.Head.head_wpRoInd_call rfl (hR16 _ _ _ _ ?_)
            dsimp only [pmReadU16Spec, vals, Arg.val]
            refine ⟨b0, b1, hbr, ?_⟩
            by_cases hge : numOffered.toNat ≤ (pmReadU16Bv b0 b1).toNat
            · rw [ite_eq_left hge] at hbody
              have hgeS :
                  (numOffered.setWidth 32).sle ((pmReadU16Bv b0 b1).setWidth 32) = true := by
                rw [bv16_zext32_sge_iff]; exact decide_eq_true hge
              sym => fsteps
            · rw [ite_eq_right hge] at hbody
              rcases hbody with ⟨hm, hQ⟩
              have hltS :
                  (numOffered.setWidth 32).sle ((pmReadU16Bv b0 b1).setWidth 32) = false := by
                rw [bv16_zext32_sge_iff]; exact decide_eq_false hge
              obtain ⟨oldV, hmCell⟩ := region_to_cell_bits (w := 16) rfl rfl hm
              clear hm
              sym => fsteps; tactic => framecalc

#assert_std3 bssl_tls13_parse_sh_psk_ext_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13PskMtls
